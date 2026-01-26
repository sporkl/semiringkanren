(* variable types *)
type adt = Unit | Sum of adt * adt | Prod of adt * adt | TVar of string

(* variable is a name with a type *)
type var = string * adt

(* value types *)
type adv = Sole | Left of adv | Right of adv | Pair of adv * adv | Var of var

(* expression *)
type 'elt sk =
  | Succeed
  | Fail
  | Conj of 'elt sk * 'elt sk
  | Disj of 'elt sk * 'elt sk
  | Fresh of var * 'elt sk
  | Rel of string * adv list
  | Eqo of adv * adv
  | Neqo of adv * adv
  | Factor of 'elt

(* relation *)
type 'elt rel = { name : string; args : var list; body : 'elt sk }

(* program *)
type 'elt sk_prgm = 'elt rel list

(* MACROS *)

(* generate a new variable symbol *)
let gensym =
  let count = Atomic.make 0 in
  fun ?(s = "gensym") () ->
    let c = Atomic.fetch_and_add count 1 in
    "_" ^ s ^ string_of_int c

(* fundamental constructors *)
let lefto ab a = Eqo (ab, Left a)
let righto ab b = Eqo (ab, Right b)
let pairo ab a b = Eqo (ab, Pair (a, b))
let soleo x = Eqo (x, Sole)

(* bool type and values *)
let bool_adt = Sum (Unit, Unit)
let false_adv = Left Sole
let true_adv = Right Sole

(* relations on bool types *)
let falseo v = Eqo (v, Left Sole)
let trueo v = Eqo (v, Right Sole)

(* conjunction of a list *)
let rec conj (sks : 'elt sk list) : 'elt sk =
  match sks with [] -> Succeed | a :: d -> Conj (a, conj d)

(* disjunction of a list *)
let rec disj (sks : 'elt sk list) : 'elt sk =
  match sks with [] -> Fail | a :: d -> Disj (a, disj d)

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

let tvar_lookup (tvar_env : (string * 'a) list) (tvar : string) : 'a =
  Option.get @@ List.find_map (fun (x, a) -> if x = tvar then Some a else None) tvar_env

(* size of an adt, optional argument with association list of type variable sizes *)
let rec adt_size ?(tvars : (string * int) list = []) (t : adt) : int =
  match t with
  | Unit -> 1
  | Sum (x, y) -> adt_size x + adt_size y
  | Prod (x, y) -> adt_size x * adt_size y
  | TVar tvar -> tvar_lookup tvars tvar

(* size of an adv, optional argument with association list of type variable sizes *)
let rec adv_size ?(tvars : (string * int) list = []) (v : adv) : int =
  match v with
  | Sole -> 1
  | Left a -> adv_size a
  | Right b -> adv_size b
  | Pair (a, b) -> (adv_size a) * (adv_size b)
  | Var (_x, xt) -> adt_size ~tvars xt

(* check that an adv inhabits a given type *)
let rec adv_has_type (v : adv) (t : adt) : bool =
  match (v, t) with
  | Sole, Unit -> true
  | Left a, Sum (at, _bt) -> adv_has_type a at
  | Right b, Sum (_at, bt) -> adv_has_type b bt
  | Pair (a, b), Prod (at, bt) -> adv_has_type a at && adv_has_type b bt
  | Var (_x, xt), _ when xt = t -> true
  | Var (_x, TVar tvar1), TVar tvar2 when tvar1 = tvar2 -> true
  | _ -> false

(* size of a list of vars *)
let env_size ?(tvars : (string * int) list = []) env =
  List.fold_left (fun acc x -> acc + adt_size ~tvars (snd x)) 0 env

(* create freshes with given type *)
let rec create_freshes (vars : var list) (body : 'elt sk) : 'elt sk =
  match vars with
  | [] -> body
  | var :: rest_vars -> create_freshes rest_vars (Fresh (var, body))

let rec string_of_adv (v : adv) : string =
  match v with
  | Sole -> "Sole"
  | Left x -> "Left (" ^ (string_of_adv x) ^ ")"
  | Right x -> "Right (" ^ (string_of_adv x) ^ ")"
  | Pair (x, y) -> "Pair (" ^ (string_of_adv x) ^ ", " ^ (string_of_adv y) ^ ")"
  | Var (n, _t) -> n
