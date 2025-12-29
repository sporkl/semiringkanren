(* variable types *)
type adt = Unit | Sum of adt * adt | Prod of adt * adt

(* value types, used for output *)
type adv = Sole | Left of adv | Right of adv | Pair of adv * adv

(* variable is a DeBruijn index with a type *)
type var = string * adt

(* expression *)
type 'elt sk =
  | Succeed
  | Fail
  | Conj of 'elt sk * 'elt sk
  | Disj of 'elt sk * 'elt sk
  | Fresh of var * 'elt sk
  | Rel of string * var list
  | Eqo of var * var
  | Neqo of var * var
  | Soleo of var
  | Lefto of var * var (* a + b, a *)
  | Righto of var * var (* a + b, b *)
  | Pairo of var * var * var (* a * b, a, b *)
  | Factor of 'elt

(* relation *)
type 'elt rel = { name : string; args : var list; body : 'elt sk }

(* program *)
type 'elt sk_prgm = 'elt rel list

(* MACROS *)

(* generate a new variable symbol *)
let gensym = 
  let count = ref 0 in
  fun ?(s = "gensym") () -> incr count; "_" ^ s ^ (string_of_int !count)

(* bool type and values *)
let bool_adt = Sum (Unit, Unit)
let false_adv = Left Sole
let true_adv = Right Sole

(* relations on bool types *)
let falseo v =
  let unit_var = (gensym ~s:"unit" (), Unit) in
  Fresh (unit_var, Conj (Lefto (v, unit_var), Soleo unit_var))

let trueo v =
  let unit_var = (gensym ~s:"unit" (), Unit) in
  Fresh (unit_var, Conj (Righto (v, unit_var), Soleo unit_var))

(* conjunction of a list *)
let rec conj (sks : 'elt sk list) : 'elt sk =
  match sks with [] -> Succeed | a :: d -> Conj (a, conj d)

(* disjunction of a list *)
let rec disj (sks : 'elt sk list) : 'elt sk =
  match sks with [] -> Fail | a :: d -> Disj (a, disj d)

(* check that a variable has a set value *)
let rec var_has_val (vr : var) (vl : adv) =
  let _vv, vt = vr in
  match (vt, vl) with
  | Unit, Sole -> Soleo vr
  | Sum (lt, _rt), Left clv ->
      let l = (gensym ~s:"lv" (), lt) in
      Fresh (l, Conj (Lefto (vr, l), var_has_val l clv))
  | Sum (_lt, rt), Right crv ->
      let r = (gensym ~s:"rv" (), rt) in
      Fresh (r, Conj (Righto (vr, r), var_has_val r crv))
  | Prod (lt, rt), Pair (clv, crv) ->
      let l = (gensym ~s:"lv" (), lt) in
      let r = (gensym ~s:"rv" (), rt) in
      Fresh
        ( l,
          Fresh
            ( r,
              Conj
                ( Pairo (vr, l, r),
                  Conj (var_has_val l clv, var_has_val r crv) ) ) )
  | _ -> invalid_arg "Variable type does not match value type!"

(* check that a variable avoids a set value *)
(* boils down to swapping left and right at highest points possible *)
(* only works for types that contain a sum type *)
let rec var_avoids_val (vr : var) (vl : adv) =
  let _vv, vt = vr in
  match (vt, vl) with
  | Unit, Sole -> Fail
  | Sum (lt, rt), Left clv ->
      let l = (gensym ~s:"lv" (), lt) in
      let r = (gensym ~s:"rv" (), rt) in
      Disj
        ( Fresh
            ( l,
              (* either value is avoided deeper in type *)
              Conj (Lefto (vr, l), var_avoids_val l clv) ),
          Fresh
            ( r,
              (* or value is avoided here *)
              Righto (vr, r) ) )
  | Sum (lt, rt), Right crv ->
      let l = (gensym ~s:"lv" (), lt) in
      let r = (gensym ~s:"rv" (), rt) in
      Disj
        ( Fresh
            ( l,
              (* either value is avoided here *)
              Lefto (vr, l) ),
          Fresh
            ( r,
              (* or value is avoided deeper in the type *)
              Conj (Righto (vr, r), var_avoids_val r crv)
            ) )
  | Prod (lt, rt), Pair (clv, crv) ->
      let l = (gensym ~s:"lv" (), lt) in
      let r = (gensym ~s:"rv" (), rt) in
      Fresh
        ( l,
          Fresh
            ( r,
              Conj
                ( Pairo (vr, l, r),
                  Disj
                    ( (* as long as value is avoided at least once deeper, we're good *)
                      var_avoids_val l clv,
                      var_avoids_val r crv ) ) ) )
  | _ -> invalid_arg "Type and value do not match!"

(* sum type corresponding to nats with s as the max value *)
let rec nat_adt s = match s with 1 -> Unit | m -> Sum (Unit, nat_adt (m - 1))

(* construct value of nat n corresponding to nat_adt s *)
let rec nat_adv s n =
  if n = 0 then
    if s = 1 then Sole (* built up enough successors already *) else Left Sole
  else Right (nat_adv (s - 1) (n - 1))

(* prod of bools corresponding to nats with s as near-max value *)
(* min value for s is 2 *)
let rec bin_adt s =
  match s with
  | 1 -> bool_adt (* handle non-power-of-2 args *)
  | 2 -> bool_adt
  | m -> Prod (bool_adt, bin_adt (m / 2))

(* construct value of nat n corresponding to bin_adt s *)
(* big endian, so cleanly maps to unary *)
let rec bin_adv_help s n acc =
  if s = 1 then acc
  else if n mod 2 = 0 then bin_adv_help (s / 2) (n / 2) (Pair (true_adv, acc))
  else bin_adv_help (s / 2) (n / 2) (Pair (false_adv, acc))

let bin_adv s n =
  let rightbit = if n mod 2 = 0 then true_adv else false_adv in
  bin_adv_help (s / 2) (n / 2) rightbit

(* HELPER FUNCTIONS *)

(* size of an adt *)
let rec adt_size (t : adt) : int =
  match t with
  | Unit -> 1
  | Sum (x, y) -> adt_size x + adt_size y
  | Prod (x, y) -> adt_size x * adt_size y

(* size of a list of vars *)
let env_size env = List.fold_left (fun acc x -> acc + adt_size (snd x)) 0 env

(* create freshes with given type *)
let rec create_freshes (vars : var list) (body : 'elt sk) : 'elt sk =
  match vars with
  | [] -> body
  | var :: rest_vars -> create_freshes rest_vars (Fresh (var, body))
