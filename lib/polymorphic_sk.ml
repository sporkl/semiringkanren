open Sk

(* NOTE: Polymorphic_sk only works properly under semirings where x + y = x or y! I think *)

(* uniquify tvars *)

let rec extract_adt_tvars (typ : adt) : string list =
  match typ with
  | Unit -> []
  | Sum (lt, rt) -> List.sort_uniq compare ((extract_adt_tvars lt) @ (extract_adt_tvars rt))
  | Prod (lt, rt) -> List.sort_uniq compare ((extract_adt_tvars lt) @ (extract_adt_tvars rt))
  | TVar s -> [s]

let rec uniquify_tvars_adt tvar_map typ =
  match typ with
  | Unit -> Unit
  | Sum (a, b) -> Sum (uniquify_tvars_adt tvar_map a, uniquify_tvars_adt tvar_map b)
  | Prod (a, b) -> Prod (uniquify_tvars_adt tvar_map a, uniquify_tvars_adt tvar_map b)
  | TVar s -> TVar (tvar_lookup tvar_map s)

let rec uniquify_tvars_adv tvar_map value =
  match value with
  | Sole -> Sole
  | Left x -> Left (uniquify_tvars_adv tvar_map x)
  | Right y -> Right (uniquify_tvars_adv tvar_map y)
  | Pair (x, y) -> Pair (uniquify_tvars_adv tvar_map x, uniquify_tvars_adv tvar_map y)
  | Var (vn, vt) -> Var (vn, uniquify_tvars_adt tvar_map vt)

let rec uniquify_tvars_sk tvar_map exp =
  match exp with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (e1, e2) -> Conj (uniquify_tvars_sk tvar_map e1, uniquify_tvars_sk tvar_map e2)
  | Disj (e1, e2) -> Disj (uniquify_tvars_sk tvar_map e1, uniquify_tvars_sk tvar_map e2)
  | Fresh ((vn, vt), body) -> Fresh ((vn, uniquify_tvars_adt tvar_map vt), uniquify_tvars_sk tvar_map body)
  | Rel (name, args) -> Rel (name, List.map (uniquify_tvars_adv tvar_map) args)
  | Eqo (v1, v2) -> Eqo (uniquify_tvars_adv tvar_map v1, uniquify_tvars_adv tvar_map v2)
  | Neqo (v1, v2) -> Neqo (uniquify_tvars_adv tvar_map v1, uniquify_tvars_adv tvar_map v2)
  | Factor x -> Factor x

let uniquify_tvars_rel (r : 'elt rel) : 'elt rel =
  let tvars = List.sort_uniq compare (List.concat_map (fun v -> extract_adt_tvars (snd v)) r.args) in
  let tvar_rename_map = List.map (fun s -> (s, gensym ~s:("tvar_" ^ s) ())) tvars in
  {
    name = r.name;
    args = List.map (fun (n, t) -> (n, uniquify_tvars_adt tvar_rename_map t)) r.args;
    body = uniquify_tvars_sk tvar_rename_map r.body
  }

let uniquify_tvars_sk_prgm (p : 'elt sk_prgm) : 'elt sk_prgm =
  List.map uniquify_tvars_rel p

(* compile rel calls *)

(* tracks a real var and a polymorphic var, used to enforce they have the same eqo/neqo patterns *)
(* validity_var tracks if they are valid to use, or "none" if they are always valid *)
type pattern_var = {
  poly_var : var; (* var of polymorphic type *)
  conc_var : adv; (* corresponding passed argument *)
}

let rec adt_contains_tvar (typ : adt) : bool =
  match typ with
  | Unit -> false
  | Sum (a, b) -> (adt_contains_tvar a) || (adt_contains_tvar b)
  | Prod (a, b) -> (adt_contains_tvar a) || (adt_contains_tvar b)
  | TVar _ -> true

(* takes the external argument value and rel-internal argument value (extracted as a var), and unifies what it can, and extracting pattern_vars for what it can't *)
(* returns an sk that does the unify/extraction, a list of used fresh variables to generate, and a pairing of concrete values with extracted type variables ("pattern vars") *)
let rec unify_or_extract_pattern_var (outer : adv) (inner : var) : 'elt sk * var list * pattern_var list =
  let _, inner_t = inner in
  if not (adt_contains_tvar inner_t) then
    Eqo (outer, Var inner), [], []
  else
    match outer, inner_t with
    | Sole, Unit -> Succeed, [], [] (* in practice this case should be ruled out by earlier if *)
    | Left x, Sum (at, _bt) ->
        let var_at = (gensym ~s:"var_at" ()), at in
        let body_left, vars_left, body_left_pattern_vars = unify_or_extract_pattern_var x var_at in
        Conj (
          Eqo (Var inner, Left (Var var_at)),
          body_left),
        var_at :: vars_left,
        body_left_pattern_vars
    | Right y, Sum (_at, bt) ->
        let var_bt = (gensym ~s:"var_bt" ()), bt in
        let body_right, vars_right, body_right_pattern_vars = unify_or_extract_pattern_var y var_bt in
        Conj (
          Eqo (Var inner, Right (Var var_bt)),
          body_right),
        var_bt :: vars_right,
        body_right_pattern_vars
    | Pair (x, y), Prod (at, bt) ->
        let var_at = (gensym ~s:"var_at" ()), at in
        let var_bt = (gensym ~s:"var_bt" ()), bt in
        let body_left, vars_left, body_left_pattern_vars = unify_or_extract_pattern_var x var_at in
        let body_right, vars_right, body_right_pattern_vars = unify_or_extract_pattern_var y var_bt in
        Conj (
          Eqo (Var inner, Pair (Var var_at, Var var_bt)),
          Conj (
            body_left,
            body_right)),
        var_at :: var_bt :: (vars_left @ vars_right),
        body_left_pattern_vars @ body_right_pattern_vars
    | Var (v, Unit), Unit -> Eqo (Var (v, Unit), Sole), [], [] (* should also be ruled out *)
    | Var (_v, Sum (xt, yt)), Sum (at, bt) ->
        let var_xt = (gensym ~s:"var_xt" ()), xt in
        let var_yt = (gensym ~s:"var_yt" ()), yt in
        let var_at = (gensym ~s:"var_at" ()), at in
        let var_bt = (gensym ~s:"var_bt" ()), bt in
        let body_left, vars_left, body_left_pattern_vars = unify_or_extract_pattern_var (Var var_xt) var_at in
        let body_right, vars_right, body_right_pattern_vars = unify_or_extract_pattern_var (Var var_yt) var_bt in
        Disj (
          Conj (
            Eqo (outer, Left (Var var_xt)),
            Conj (
              Eqo (Var inner, Left (Var var_at)),
              body_left)),
          Conj (
            Eqo (outer, Right (Var var_yt)),
            Conj (
              Eqo (Var inner, Right (Var var_bt)),
              body_right))),
        var_xt :: var_yt :: var_at :: var_bt :: (vars_left @ vars_right),
        body_left_pattern_vars @ body_right_pattern_vars
    | Var (_v, Prod (xt, yt)), Prod (at, bt) ->
        let var_xt = (gensym ~s:"var_xt" ()), xt in
        let var_yt = (gensym ~s:"var_yt" ()), yt in
        let var_at = (gensym ~s:"var_at" ()), at in
        let var_bt = (gensym ~s:"var_bt" ()), bt in
        let body_left, vars_left, body_left_pattern_vars = unify_or_extract_pattern_var (Var var_xt) var_at in
        let body_right, vars_right, body_right_pattern_vars = unify_or_extract_pattern_var (Var var_yt) var_bt in
        conj [
          Eqo (outer, Pair (Var var_xt, Var var_yt));
          Eqo (Var inner, Pair (Var var_at, Var var_bt));
          body_left;
          body_right
        ],
        var_xt :: var_yt :: var_at :: var_bt :: (vars_left @ vars_right),
        body_left_pattern_vars @ body_right_pattern_vars
    | _, TVar _s ->
        Succeed,
        [],
        [{poly_var = inner; conc_var = outer}]
    | _ -> invalid_arg "outer and inner types do not match!"

(* basically just append-map over unify_or_extract_pattern_var *)
let rec unify_or_extract_pattern_var_all (outers : adv list) (inners : var list) : 'elt sk * var list * pattern_var list =
  match outers, inners with
  | [], [] -> Succeed, [], []
  | out :: outs, inn :: inns ->
      let rest_sk, rest_vars, rest_pattern_vars = unify_or_extract_pattern_var_all outs inns in
      let first_sk, first_vars, first_pattern_vars = unify_or_extract_pattern_var out inn in
      Conj (first_sk, rest_sk), first_vars @ rest_vars, first_pattern_vars @ rest_pattern_vars
  | _ -> invalid_arg "Different number of outers and inners!"

(* list_tvars_in_pattern_vars : pattern_var list -< string list *)
let rec list_tvars_in_pattern_vars (pattern_vars : pattern_var list) : string list =
  match pattern_vars with
  | [] -> []
  | pv :: pvs ->
      let rest_tvars = list_tvars_in_pattern_vars pvs in
      let[@warning "-partial-match"] (_n, TVar s) = pv.poly_var in
      List.sort_uniq compare (s :: rest_tvars)

(* partition pattern vars by tvar *)
let partition_pattern_vars_by_tvar (pattern_vars : pattern_var list) : pattern_var list list =
  List.map
    (fun polyt ->
      List.filter
        (fun pv ->
          let[@warning "-partial-match"] (_n, TVar s) = pv.poly_var in
          s = polyt)
        pattern_vars)
    (list_tvars_in_pattern_vars pattern_vars)

(* generates code to match eqo/neqo patterns between two pattern_vars *)
let enforce_equality_pattern (x : pattern_var) (y : pattern_var) : 'elt sk =
  Disj (
    Conj (
      Eqo (Var x.poly_var, Var y.poly_var),
      Eqo (x.conc_var, y.conc_var)),
    Conj (
      Neqo (Var x.poly_var, Var y.poly_var),
      Neqo (x.conc_var, y.conc_var))) 

(* returns all combinations of 2 elements of a list *)
let rec list_choose_two (x_list : 'a list) : ('a * 'a) list =
  match x_list with
  | [] -> []
  | x :: xs -> (List.map (Pair.make x) xs) @ (list_choose_two xs)

let call_polymorphic_rel (name : string) (args : adv list) (inner_ts : adt list) : 'elt sk =
  (* generate new variables for the inner rel args *)
  let called_rel_arg_vars = List.map (fun t -> gensym ~s:"parg" (), t) inner_ts in
  (* call the relation with new freshes *)
  let call_rel_sk = Rel (name, List.map (fun v -> Var v) called_rel_arg_vars) in
  (* extract out the needed variables *)
  let extract_pattern_vars_sk, needed_extraction_vars, extracted_pattern_vars =
    unify_or_extract_pattern_var_all args called_rel_arg_vars
  in
  (* partition by type variable *)
  let partitioned_pattern_vars = partition_pattern_vars_by_tvar extracted_pattern_vars in
  (* for each partition, generate combinations of 2 pattern vars *)
  let paired_partitioned_pattern_vars = List.map list_choose_two partitioned_pattern_vars in
  (* for each partition, enforce equality pattern *)
  let enforce_equality_patterns_sk = 
    conj @@
      List.map
        (fun part ->
          conj @@
            List.map (fun (pv1, pv2) -> enforce_equality_pattern pv1 pv2) part)
        paired_partitioned_pattern_vars
  in
  (* tie everything together *)
  create_freshes
    (called_rel_arg_vars @ needed_extraction_vars)
    (conj [
      call_rel_sk;
      extract_pattern_vars_sk;
      enforce_equality_patterns_sk
    ])

let rec call_polymorphic_rels_sk (rels : 'elt sk_prgm) (exp : 'elt sk) : 'elt sk =
  match exp with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (e1, e2) -> Conj (call_polymorphic_rels_sk rels e1, call_polymorphic_rels_sk rels e2)
  | Disj (e1, e2) -> Disj (call_polymorphic_rels_sk rels e1, call_polymorphic_rels_sk rels e2)
  | Fresh (var, body) -> Fresh (var, call_polymorphic_rels_sk rels body)
  | Rel (name, args) ->
      let the_rel = List.find (fun r -> r.name = name) rels in
      call_polymorphic_rel name args (List.map snd the_rel.args)
  | Eqo (x, y) -> Eqo (x, y)
  | Neqo (x, y) -> Neqo (x, y)
  | Factor w -> Factor w

(* count var sizes and update *)

(* not 100% confident about sum case... *)
let rec count_tvar_adt_occurrences (typ : adt) (tv : string) : int =
  match typ with
  | Unit -> 0
  | Sum (lt, rt) -> max (count_tvar_adt_occurrences lt tv) (count_tvar_adt_occurrences rt tv)
  | Prod (lt, rt) -> (count_tvar_adt_occurrences lt tv) + (count_tvar_adt_occurrences rt tv)
  | TVar s -> if s = tv then 1 else 0

let rec count_tvar_adv_occurrences (value : adv) (tv : string) : int =
  match value with
  | Sole -> 0
  | Left v -> count_tvar_adv_occurrences v tv
  | Right v -> count_tvar_adv_occurrences v tv
  | Pair (v1, v2) -> (count_tvar_adv_occurrences v1 tv) + (count_tvar_adv_occurrences v2 tv)
  | Var (_, t) -> count_tvar_adt_occurrences t tv

let rec count_tvar_sk_occurrences (e : 'elt sk) (tv : string) : int =
  match e with
  | Succeed -> 0
  | Fail -> 0
  | Conj (e1, e2) -> (count_tvar_sk_occurrences e1 tv) + (count_tvar_sk_occurrences e2 tv)
  | Disj (e1, e2) -> (count_tvar_sk_occurrences e1 tv) + (count_tvar_sk_occurrences e2 tv)
  | Fresh (_, body) -> count_tvar_sk_occurrences body tv
  | Rel (_, args) ->
      List.fold_left (fun acc arg -> acc + (count_tvar_adv_occurrences arg tv)) 0 args
  | Eqo (v1, v2) -> (count_tvar_adv_occurrences v1 tv) + (count_tvar_adv_occurrences v2 tv)
  | Neqo (v1, v2) -> (count_tvar_adv_occurrences v1 tv) + (count_tvar_adv_occurrences v2 tv)
  | Factor _ -> 0

let count_tvar_sk_prgm_occurrences (prgm : 'elt sk_prgm) (tv : string) : int =
  (* only want to count size in the rel where the tvar originated *)
  let rel_with_tv =
    List.find
      (fun rel -> 
        let arg_ts = List.map snd rel.args in
        List.mem tv (List.concat_map extract_adt_tvars arg_ts))
      prgm
  in
  max 1 (count_tvar_sk_occurrences rel_with_tv.body tv)

let rec replace_tvars_in_adt (tvar_map : (string * adt) list) (typ : adt) : adt =
  match typ with
  | Unit -> Unit
  | Sum (lt, rt) -> Sum (replace_tvars_in_adt tvar_map lt, replace_tvars_in_adt tvar_map rt)
  | Prod (lt, rt) -> Prod (replace_tvars_in_adt tvar_map lt, replace_tvars_in_adt tvar_map rt)
  | TVar s -> List.assoc s tvar_map

let rec replace_tvars_in_adv (tvar_map : (string * adt) list) (value : adv) : adv =
  match value with
  | Sole -> Sole
  | Left v -> Left (replace_tvars_in_adv tvar_map v)
  | Right v -> Right (replace_tvars_in_adv tvar_map v)
  | Pair (v, w) -> Pair (replace_tvars_in_adv tvar_map v, replace_tvars_in_adv tvar_map w)
  | Var (n, t) -> Var (n, replace_tvars_in_adt tvar_map t)

let rec replace_tvars_in_sk (tvar_map : (string * adt) list) (exp : 'elt sk) : 'elt sk =
  match exp with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (e1, e2) -> Conj (replace_tvars_in_sk tvar_map e1, replace_tvars_in_sk tvar_map e2)
  | Disj (e1, e2) -> Disj (replace_tvars_in_sk tvar_map e1, replace_tvars_in_sk tvar_map e2)
  | Fresh ((vn, vt), body) ->
      Fresh ((vn, replace_tvars_in_adt tvar_map vt), replace_tvars_in_sk tvar_map body)
  | Rel (rn, args) -> Rel (rn, List.map (replace_tvars_in_adv tvar_map) args)
  | Eqo (v1, v2) -> Eqo (replace_tvars_in_adv tvar_map v1, replace_tvars_in_adv tvar_map v2)
  | Neqo (v1, v2) -> Neqo (replace_tvars_in_adv tvar_map v1, replace_tvars_in_adv tvar_map v2)
  | Factor x -> Factor x

let replace_tvars_in_rel (tvar_sizes : (string * int) list) (r : 'elt rel) : 'elt rel =
  let tvar_reified_adts = List.map (fun (tv, size) -> (tv, nat_adt size)) tvar_sizes in
  {
    name = r.name;
    args = List.map (fun (vn, vt) -> (vn, replace_tvars_in_adt tvar_reified_adts vt)) r.args;
    body = replace_tvars_in_sk tvar_reified_adts r.body
  }

let reify_sk_prgm_tvars (prgm : 'elt sk_prgm) : 'elt sk_prgm =
  let all_tvars =
    List.sort_uniq compare
      (List.concat_map 
        (fun rel -> List.concat_map (fun (_, t) -> extract_adt_tvars t) rel.args)
        prgm)
  in
  let tvar_sizes = List.map (fun s -> s, count_tvar_sk_prgm_occurrences prgm s) all_tvars in
  List.map (replace_tvars_in_rel tvar_sizes) prgm

(* put it all together *)

let compile_polymorphic_sk_prgm (prgm : 'elt sk_prgm) : 'elt sk_prgm =
  (* uniquify tvars *)
  let uniquified_prgm = uniquify_tvars_sk_prgm prgm in
  (* compile relation calls *)
  let rels_called_prgm =
    List.map
      (fun r ->
        {r with body = call_polymorphic_rels_sk uniquified_prgm r.body})
      uniquified_prgm
  in
  (* reify tvars *)
  reify_sk_prgm_tvars rels_called_prgm

