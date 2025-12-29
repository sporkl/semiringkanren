open Sk
module Sat = Msat_sat
module E = Sat.Int_lit
module F = Msat_tseitin.Make (E)

let rec bind_vars (avs : var list) (bvs : var list) : 'elt sk =
  match (avs, bvs) with
  | [], [] -> Succeed
  | av :: avds, bv :: bvds -> Conj (Eqo (av, bv), bind_vars avds bvds)
  | _ -> invalid_arg "both arguments must be same size"

let rec unroll_recursions (exp : 'elt sk) (rels : bool sk_prgm) (gas : int) :
    'elt sk =
  match exp with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (e1, e2) ->
      Conj (unroll_recursions e1 rels gas, unroll_recursions e2 rels gas)
  | Disj (e1, e2) ->
      Disj (unroll_recursions e1 rels gas, unroll_recursions e2 rels gas)
  | Fresh (t, body) -> Fresh (t, unroll_recursions body rels gas)
  | Rel (name, args) ->
      if gas = 0 then Fail
      else
        let new_vars = List.map (fun (_vv, vt) -> (gensym ~s:"arg" (), vt)) args in
        let old_vars = args in
        let bound_var_exp = bind_vars new_vars old_vars in
        let body = (List.find (fun r -> r.name = name) rels).body in
        create_freshes new_vars
          (Conj (bound_var_exp, unroll_recursions body rels (gas - 1)))
  | Eqo (a, b) -> Eqo (a, b)
  | Neqo (a, b) -> Neqo (a, b)
  | Soleo a -> Soleo a
  | Lefto (ab, a) -> Lefto (ab, a)
  | Righto (ab, b) -> Righto (ab, b)
  | Pairo (ab, a, b) -> Pairo (ab, a, b)
  | Factor x -> Factor x

type satvar = SatUnit | SatVar of E.t | SatPair of satvar * satvar
type named_satvar = string * satvar

let rec string_of_satvar sv =
  match sv with
  | SatUnit -> "SatUnit"
  | SatVar _ -> "SatVar"
  | SatPair (a, b) ->
      "SatPair (" ^ string_of_satvar a ^ ", " ^ string_of_satvar b ^ ")"

let rec satvar_of_adt typ =
  match typ with
  | Unit -> SatUnit
  | Sum (Unit, Unit) -> SatVar (E.fresh ())
  | Prod (a, b) -> SatPair (satvar_of_adt a, satvar_of_adt b)
  | Sum (_, _) -> invalid_arg "doesn't handle non-bool sums"

let named_satvar_of_var (v, vt) =
  (v, satvar_of_adt vt)

(* vars unified with unit should be true *)
(* otherwise unify via recursion and equality *)
let rec unify_satvars sv1 sv2 =
  match (sv1, sv2) with
  | SatUnit, SatUnit -> F.f_true
  | SatVar v1, SatVar v2 -> F.make_equiv (F.make_atom v1) (F.make_atom v2)
  | SatPair (sv1a, sv1d), SatPair (sv2a, sv2d) ->
      F.make_and [ unify_satvars sv1a sv2a; unify_satvars sv1d sv2d ]
  | _ -> invalid_arg "Can only unify SatVars of same type"

let unify_named_satvars nsv1 nsv2 =
  unify_satvars (snd nsv1) (snd nsv2)

(* env has satdts at index corresponding to variable number *)
let rec sat_of_sk (exp : bool sk) (env : named_satvar list) : F.t =
  match exp with
  | Succeed -> F.f_true
  | Fail -> F.f_false
  | Conj (e1, e2) -> F.make_and [ sat_of_sk e1 env; sat_of_sk e2 env ]
  | Disj (e1, e2) -> F.make_or [ sat_of_sk e1 env; sat_of_sk e2 env ]
  | Fresh (v, body) -> sat_of_sk body (named_satvar_of_var v :: env)
  | Rel (_name, _args) -> invalid_arg "sat_of_sk doesn't handle recursions!"
  | Eqo ((an, _at), (bn, _bt)) ->
      let nsv1 = List.find (fun (n, _sv) -> n = an) env in
      let nsv2 = List.find (fun (n, _sv) -> n = bn) env in
      unify_named_satvars nsv1 nsv2
  | Neqo ((an, _at), (bn, _bt)) ->
      let nsv1 = List.find (fun (n, _sv) -> n = an) env in
      let nsv2 = List.find (fun (n, _sv) -> n = bn) env in
      F.make_not (unify_named_satvars nsv1 nsv2)
  | Soleo _a -> F.f_true
  | Lefto ((abn, Sum (Unit, Unit)), (_av, Unit)) ->
      (* should be true if ab is true *)
      let[@warning "-partial-match"] _, (SatVar atom) = List.find (fun (n, _sv) -> n = abn) env in
      F.make_atom atom
  | Lefto (_, _) ->
      invalid_arg "Lefto can only be applied to Sum (Unit, Unit) in SAT"
  | Righto ((abn, Sum (Unit, Unit)), (_bv, Unit)) ->
      (* should be true if ab is false *)
      let[@warning "-partial-match"] _, (SatVar atom) = List.find (fun (n, _sv) -> n = abn) env in
      F.make_not (F.make_atom atom)
  | Righto (_, _) ->
      invalid_arg "Righto can only be applied to Sum (Unit, Unit) in SAT"
  | Pairo ((abn, _), (an, _), (bn, _)) ->
      let[@warning "-partial-match"] _, (SatPair (absva, absvd)) =
        List.find (fun (n, _sv) -> n = abn) env
      in
      let _, asv = List.find (fun (n, _sv) -> n = an) env in
      let _, bsv = List.find (fun (n, _sv) -> n = bn) env in
      F.make_and [ unify_satvars absva asv; unify_satvars absvd bsv ]
  | Factor x -> if x then F.f_true else F.f_false

let rec reify_satvar evalr v =
  match v with
  | SatUnit -> Sole
  | SatVar sv -> if evalr sv then Left Sole else Right Sole
  | SatPair (a, d) -> Pair (reify_satvar evalr a, reify_satvar evalr d)

let rec prevent_satvar_solution v s =
  match (v, s) with
  | SatUnit, Sole -> F.f_true
  | SatVar sv, Left Sole -> F.make_not (F.make_atom sv)
  | SatVar sv, Right Sole -> F.make_atom sv
  | SatPair (av, dv), Pair (a, d) ->
      F.make_or [ prevent_satvar_solution av a; prevent_satvar_solution dv d ]
  | _ -> invalid_arg "satvar does not match solution"

(* assumes solver is initialized to produce a unique solution when run *)
let rec sat_eval_sk_prgm_help solver sat_args solutions =
  match Sat.solve solver with
  | Unsat _ -> solutions
  | Sat r ->
      let solution = List.map (reify_satvar r.eval) sat_args in
      let tighten_each = List.map2 prevent_satvar_solution sat_args solution in
      let tighten = F.make_cnf (F.make_or tighten_each) in
      Sat.assume solver tighten ();
      sat_eval_sk_prgm_help solver sat_args (solution :: solutions)

let sat_eval_sk_prgm (gas : int) (p : bool sk_prgm) (name : string) =
  let rel_orig = List.find (fun r -> r.name = name) p in
  let comp_p = Bitstring_sk.compile_sk_prgm p in
  let rel_to_convert = List.find (fun r -> r.name = name) comp_p in
  let rel_unrolled = unroll_recursions rel_to_convert.body comp_p gas in
  let sat_args = List.map named_satvar_of_var rel_to_convert.args in
  let rel_tseitin = sat_of_sk rel_unrolled sat_args in
  let prgm_cnf = F.make_cnf rel_tseitin in
  let solver = Sat.create () in
  Sat.assume solver prgm_cnf ();
  let comp_sols = sat_eval_sk_prgm_help solver (List.map snd sat_args) [] in
  let decomp_sols =
    List.map (List.map2 (Fun.flip Bitstring_sk.decompile_adv) (List.map snd rel_orig.args)) comp_sols
  in
  List.map (fun x -> (true, x)) decomp_sols

(* match Sat.solve solver with *)
(* | Unsat _ -> None *)
(* | Sat r -> Some (List.map (reify_satvar r.eval) sat_args) *)

let sat_eval_sk_prgm_maino gas p = sat_eval_sk_prgm gas p "maino"
