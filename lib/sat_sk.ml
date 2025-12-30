open Sk
module Sat = Msat_sat
module E = Sat.Int_lit
module F = Msat_tseitin.Make (E)

let rec bind_vars (avs : var list) (bvs : var list) : 'elt sk =
  match (avs, bvs) with
  | [], [] -> Succeed
  | av :: avds, bv :: bvds -> Conj (Eqo (Var av, Var bv), bind_vars avds bvds)
  | _ -> invalid_arg "both arguments must be same size"

let rename_variable ((vn, _vt) : var) (env_old : var list) (env_new : var list) : var =
  let idx = Option.get (List.find_index (fun (n, _t) -> n = vn) env_old) in
  List.nth env_new idx

let rec rename_variables_adv (v : adv) (env_old : var list) (env_new : var list) : adv =
  match v with 
  | Sole -> Sole
  | Left x -> Left (rename_variables_adv x env_old env_new)
  | Right x -> Right (rename_variables_adv x env_old env_new)
  | Pair (x, y) -> Pair (rename_variables_adv x env_old env_new, rename_variables_adv y env_old env_new)
  | Var v -> Var (rename_variable v env_old env_new)

let rec rename_variables_sk (exp : 'elt sk) (env_old : var list) (env_new : var list) : 'elt sk =
  match exp with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (e1, e2) -> Conj (rename_variables_sk e1 env_old env_new, rename_variables_sk e2 env_old env_new)
  | Disj (e1, e2) -> Disj (rename_variables_sk e1 env_old env_new, rename_variables_sk e2 env_old env_new)
  | Fresh (v, body) -> Fresh (v, rename_variables_sk body (v :: env_old) (v :: env_new))
  | Rel (name, args) -> Rel (name, List.map (fun v -> rename_variable v env_old env_new) args)
  | Eqo (adv1, adv2) -> Eqo (rename_variables_adv adv1 env_old env_new, rename_variables_adv adv2 env_old env_new)
  | Neqo (adv1, adv2) -> Neqo (rename_variables_adv adv1 env_old env_new, rename_variables_adv adv2 env_old env_new)
  | Factor x -> Factor x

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
        let new_vars =
          List.map (fun (_vv, vt) -> (gensym ~s:"arg" (), vt)) args
        in
        let the_rel = (List.find (fun r -> r.name = name) rels) in
        let bound_var_exp = bind_vars args new_vars in
        let corrected_body = rename_variables_sk the_rel.body the_rel.args new_vars in
        create_freshes new_vars
          (Conj (bound_var_exp, unroll_recursions corrected_body rels (gas - 1)))
  | Eqo (a, b) -> Eqo (a, b)
  | Neqo (a, b) -> Neqo (a, b)
  | Factor x -> Factor x

type satadv =
  | SatUnit
  | SatFalse
  | SatTrue
  | SatPair of satadv * satadv
  | SatVar of E.t

type named_satadv =  string * satadv

let rec string_of_satadv sv =
  match sv with
  | SatUnit -> "SatUnit"
  | SatFalse -> "SatFalse"
  | SatTrue -> "SatTrue"
  | SatPair (a, b) ->
      "SatPair (" ^ string_of_satadv a ^ ", " ^ string_of_satadv b ^ ")"
  | SatVar _ -> "SatVar"

let rec satadv_of_adt typ =
  match typ with
  | Unit -> SatUnit
  | Sum (Unit, Unit) -> SatVar (E.fresh ())
  | Prod (a, b) -> SatPair (satadv_of_adt a, satadv_of_adt b)
  | Sum (_, _) -> invalid_arg "doesn't handle non-bool sums"

let named_satadv_of_var (v, vt) = (v, satadv_of_adt vt)

(* vars unified with unit should be true *)
(* otherwise unify via recursion and equality *)
let rec unify_satadvs sv1 sv2 =
  match (sv1, sv2) with
  | SatUnit, SatUnit -> F.f_true
  | SatFalse, SatFalse -> F.f_true
  | SatTrue, SatTrue -> F.f_true
  | SatPair (sv1a, sv1d), SatPair (sv2a, sv2d) ->
      F.make_and [ unify_satadvs sv1a sv2a; unify_satadvs sv1d sv2d ]
  | SatVar v, SatFalse -> F.make_not (F.make_atom v)
  | SatVar v, SatTrue -> F.make_atom v
  | SatVar v1, SatVar v2 -> F.make_equiv (F.make_atom v1) (F.make_atom v2)
  | x, SatVar v -> unify_satadvs (SatVar v) x (* swap args to avoid duplicate cases *)
  | SatFalse, SatTrue -> F.f_false
  | SatTrue, SatFalse -> F.f_false
  | _ -> invalid_arg "Can only unify SatVars of same type"

let unify_named_satadvs nsv1 nsv2 = unify_satadvs (snd nsv1) (snd nsv2)

let rec satadv_of_adv (v : adv) (env : named_satadv list) =
  match v with
  | Sole -> SatUnit
  | Left Sole -> SatFalse
  | Right Sole -> SatTrue
  | Pair (x, y) -> SatPair (satadv_of_adv x env, satadv_of_adv y env)
  | Var (vn, _vt) -> snd (List.find (fun (svn, _svv) -> vn = svn) env)
  | _ -> invalid_arg "Invalid adv for sat. Probably a sum type other than Left Sole/Right Sole"

(* env has satdts at index corresponding to variable number *)
let rec sat_of_sk (exp : bool sk) (env : named_satadv list) : F.t =
  match exp with
  (* easy cases *)
  | Succeed -> F.f_true
  | Fail -> F.f_false
  | Conj (e1, e2) -> F.make_and [ sat_of_sk e1 env; sat_of_sk e2 env ]
  | Disj (e1, e2) -> F.make_or [ sat_of_sk e1 env; sat_of_sk e2 env ]
  | Fresh (v, body) -> sat_of_sk body (named_satadv_of_var v :: env)
  | Rel (_name, _args) -> invalid_arg "sat_of_sk doesn't handle recursions!"
  (* eqo cases *)
  (* | Eqo (Var (_vn, Unit), Sole) -> F.f_true *)
  (* | Eqo (Var (vn, Sum (Unit, Unit)), Left Sole) -> *)
  (*     let[@warning "-partial-match"] _, SatVar atom = *)
  (*       List.find (fun (n, _sv) -> n = vn) env *)
  (*     in *)
  (*     F.make_atom atom *)
  (* | Eqo (Var (vn, Sum (Unit, Unit)), Right Sole) -> *)
  (*     let[@warning "-partial-match"] _, SatVar atom = *)
  (*       List.find (fun (n, _sv) -> n = vn) env *)
  (*     in *)
  (*     F.make_not (F.make_atom atom) *)
  (* | Eqo (Var (vn, Prod (lt, rt)), Pair (Var (xn, xt), Var (yn, yt))) *)
  (*   when lt = xt && rt = yt -> *)
  (*     let[@warning "-partial-match"] _, SatPair (absva, absvd) = *)
  (*       List.find (fun (n, _sv) -> n = vn) env *)
  (*     in *)
  (*     let _, xsv = List.find (fun (n, _sv) -> n = xn) env in *)
  (*     let _, ysv = List.find (fun (n, _sv) -> n = yn) env in *)
  (*     F.make_and [ unify_satadvs absva xsv; unify_satadvs absvd ysv ] *)
  (* | Eqo (Var (an, at), Var (bn, bt)) when at = bt -> *)
  (*     let nsv1 = List.find (fun (n, _sv) -> n = an) env in *)
  (*     let nsv2 = List.find (fun (n, _sv) -> n = bn) env in *)
  (*     unify_named_satadvs nsv1 nsv2 *)
  (* | Eqo (x, Var y) -> *)
  (*     sat_of_sk (Eqo (Var y, x)) env (1* swap args so don't duplicate cases *1) *)
  | Eqo (x, y) -> 
      unify_satadvs (satadv_of_adv x env) (satadv_of_adv y env)
  (* neqo cases *)
  | Neqo (x, y) ->
      F.make_not (unify_satadvs (satadv_of_adv x env) (satadv_of_adv y env))
  (* I think I can get away with this for boolean semiring *)
  (* remaining cases *)
  | Factor x -> if x then F.f_true else F.f_false

let rec reify_satadv evalr v =
  match v with
  | SatUnit -> Sole
  | SatFalse -> Left Sole
  | SatTrue -> Right Sole
  | SatPair (a, d) -> Pair (reify_satadv evalr a, reify_satadv evalr d)
  | SatVar sv -> if evalr sv then Right Sole else Left Sole

(* should generate an expression that evaluates to false if variable equals solution *)
let rec prevent_satadv_solution v s =
  match (v, s) with
  | SatUnit, Sole -> F.f_true
  | SatFalse, Left Sole -> F.f_true
  | SatTrue, Right Sole -> F.f_true
  | SatPair (av, dv), Pair (a, d) ->
      F.make_or [ prevent_satadv_solution av a; prevent_satadv_solution dv d ]
  | SatVar sv, Left Sole -> F.make_atom sv
  | SatVar sv, Right Sole -> F.make_not (F.make_atom sv)
  | _ -> invalid_arg "satadv does not match solution"

(* assumes solver is initialized to produce a unique solution when run *)
let rec sat_eval_sk_prgm_help solver sat_args solutions =
  match Sat.solve solver with
  | Unsat _ -> solutions
  | Sat r ->
      let solution = List.map (reify_satadv r.eval) sat_args in
      let tighten_each = List.map2 prevent_satadv_solution sat_args solution in
      let tighten = F.make_cnf (F.make_or tighten_each) in
      Sat.assume solver tighten ();
      sat_eval_sk_prgm_help solver sat_args (solution :: solutions)

let sat_eval_sk_prgm (gas : int) (p : bool sk_prgm) (name : string) =
  let rel_orig = List.find (fun r -> r.name = name) p in
  (* let comp_p = Bitstring_sk.compile_sk_prgm p in *)
  let comp_p = p in (* TODO: fix Bitstring_sk and reenable above line *)
  let rel_to_convert = List.find (fun r -> r.name = name) comp_p in
  let rel_unrolled = unroll_recursions rel_to_convert.body comp_p gas in
  let sat_args = List.map named_satadv_of_var rel_to_convert.args in
  let rel_tseitin = sat_of_sk rel_unrolled sat_args in
  let prgm_cnf = F.make_cnf rel_tseitin in
  let solver = Sat.create () in
  Sat.assume solver prgm_cnf ();
  let comp_sols = sat_eval_sk_prgm_help solver (List.map snd sat_args) [] in
  let decomp_sols =
    List.map
      (List.map2
         (Fun.flip Bitstring_sk.decompile_adv)
         (List.map snd rel_orig.args))
      comp_sols
  in
  List.map (fun x -> (true, x)) decomp_sols

(* match Sat.solve solver with *)
(* | Unsat _ -> None *)
(* | Sat r -> Some (List.map (reify_satvar r.eval) sat_args) *)

let sat_eval_sk_prgm_maino gas p = sat_eval_sk_prgm gas p "maino"
