open Sk

let rec compile_adt (t : adt) : adt =
  match t with
  | Unit -> Unit
  | Sum (Unit, Unit) -> Sum (Unit, Unit) (* bools still allowed *)
  | Sum (x, y) ->
      let xc = compile_adt x in
      let yc = compile_adt y in
      let c = if adt_size xc > adt_size yc then xc else yc in
      (* find bigger type *)
      Prod (bool_adt, c)
      (* put a tag in front of it *)
  | Prod (x, y) -> Prod (compile_adt x, compile_adt y)

let compile_var (v, vt) = (v, compile_adt vt)

let rec compile_adv_help (v : adv) (ct : adt) =
  match (v, ct) with
  | Sole, Unit -> Sole
  | Sole, Sum (Unit, Unit) -> Left Sole
  | Sole, Prod (a, d) -> Pair (compile_adv_help Sole a, compile_adv_help Sole d)
  | Left Sole, Sum (Unit, Unit) -> Left Sole
  | Right Sole, Sum (Unit, Unit) -> Right Sole
  | Left lv, Prod (Sum (Unit, Unit), rt) ->
      Pair (Left Sole, compile_adv_help lv rt)
  | Right rv, Prod (Sum (Unit, Unit), rt) ->
      Pair (Right Sole, compile_adv_help rv rt)
  | Pair (lv, rv), Prod (lt, rt) ->
      Pair (compile_adv_help lv lt, compile_adv_help rv rt)
  | _ ->
      invalid_arg "Either value and type don't match, or invalid compiled type"

let compile_adv v t = compile_adv_help v (compile_adt t)

(* takes compiled adv and pre-compilation type *)
let rec decompile_adv (v : adv) (t : adt) : adv =
  match v, t with
  | _, Unit -> Sole
  | Left Sole, Sum (Unit, Unit) -> Left Sole
  | Right Sole, Sum (Unit, Unit) -> Right Sole
  | Pair (Left Sole, d), Sum (at, _dt) -> Left (decompile_adv d at)
  | Pair (Right Sole, d), Sum (_at, dt) -> Right (decompile_adv d dt)
  | Pair (a, d), Prod (at, dt) ->
      Pair (decompile_adv a at, decompile_adv d dt)
  | _ -> invalid_arg "decompile_adv: something went wrong"

(* variable (of compiled type) and original type, ensures only inhabits valid values *)
let rec enforce_var_type (v : var) (ot : adt) =
  let vv, vt = v in
  match (vt, ot) with
  | Unit, Unit -> Succeed
  | Sum (Unit, Unit), Sum (Unit, Unit) -> Succeed
  | Sum (Unit, Unit), Unit -> trueo v
  | Prod (Sum (Unit, Unit), wt), Sum (at, bt) ->
      Fresh
        ( bool_adt,
          Fresh
            ( wt,
              Conj
                ( Pairo ((vv + 2, vt), (1, bool_adt), (0, wt)),
                  Disj
                    ( Conj (trueo (1, bool_adt), enforce_var_type (0, wt) at),
                      Conj (falseo (1, bool_adt), enforce_var_type (0, wt) bt)
                    ) ) ) )
  | Prod (xt, yt), Unit ->
      Fresh
        ( xt,
          Fresh
            ( yt,
              Conj
                ( Pairo ((vv + 2, vt), (1, xt), (0, yt)),
                  Conj
                    ( enforce_var_type (1, xt) Unit,
                      enforce_var_type (0, yt) Unit ) ) ) )
  | Prod (xt, yt), Prod (at, bt) ->
      Fresh
        ( xt,
          Fresh
            ( yt,
              Conj
                ( Pairo ((vv + 2, vt), (1, xt), (0, yt)),
                  Conj (enforce_var_type (1, xt) at, enforce_var_type (0, yt) bt)
                ) ) )
  | _ -> invalid_arg "Var has improperly compiled type!"

let rec count_adt_bools (t : adt) : int =
  match t with
  | Unit -> 0
  | Sum (Unit, Unit) -> 1
  | Prod (at, bt) -> count_adt_bools at + count_adt_bools bt
  | _ -> invalid_arg "passed type must be compiled"

(* unifies an adt with bool vars with debruijn indices in given inclusive range *)
let rec unify_adt_bools (v : var) (first_bv : int) (num_bv : int) : 'elt sk =
  let vv, vt = v in
  match vt with
  | Unit -> Succeed
  | Sum (Unit, Unit) ->
      if num_bv = 0 then trueo v (* force to a single value *)
      else Eqo (v, (first_bv, bool_adt))
  | Prod (xt, yt) ->
      let xt_num_bools = count_adt_bools xt in
      Fresh
        ( xt,
          Fresh
            ( yt,
              Conj
                ( Pairo ((vv + 2, vt), (1, xt), (0, yt)),
                  Conj
                    ( unify_adt_bools (1, xt) (first_bv + 2) xt_num_bools,
                      unify_adt_bools (0, yt)
                        (first_bv + 2 + xt_num_bools)
                        (num_bv - xt_num_bools) ) ) ) )
  | _ -> invalid_arg "passed type must be compiled"

(* assumes both source and target are (potentially different) compiled versions *)
(* generates code so that they both hold the same value *)
let rec coerced_unify (a : var) (b : var) =
  let av, at = a in
  let bv, bt = b in
  if adt_size at > adt_size bt then
    coerced_unify b a (* first variable should be smaller *)
  else
    let num_bools = count_adt_bools at in
    create_freshes
      (List.init num_bools (fun _ -> bool_adt))
      (Conj
         ( unify_adt_bools (av + num_bools, at) 0 num_bools,
           unify_adt_bools (bv + num_bools, bt) 0 num_bools ))

let rec compile_sk (e : 'elt sk) : 'elt sk =
  match e with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (a, b) -> Conj (compile_sk a, compile_sk b)
  | Disj (a, b) -> Disj (compile_sk a, compile_sk b)
  | Fresh (t, exp) ->
      Fresh
        ( compile_adt t,
          Conj (enforce_var_type (0, compile_adt t) t, compile_sk exp) )
  | Rel (name, args) ->
      Rel (name, List.map (fun (v, vt) -> (v, compile_adt vt)) args)
  | Eqo (a, b) -> Eqo (compile_var a, compile_var b)
  | Neqo (a, b) -> Neqo (compile_var a, compile_var b)
  | Soleo (v, vt) -> Soleo (v, compile_adt vt)
  | Lefto ((ab, Sum (Unit, Unit)), (a, Unit)) ->
      (* a + b, a *)
      Lefto ((ab, Sum (Unit, Unit)), (a, Unit))
  | Lefto ((ab, abt), (a, at)) ->
      (* a + b, a *)
      let abtc = compile_adt abt in
      let[@warning "-8"] (Prod (_, vt)) = abtc in
      (* get the compiled child type *)
      Fresh
        ( vt,
          Fresh
            ( bool_adt,
              Conj
                ( Conj
                    ( coerced_unify (1, vt) (a + 2, compile_adt at),
                      Pairo ((ab + 2, abtc), (0, bool_adt), (1, vt)) ),
                  trueo (0, bool_adt) ) ) )
  | Righto ((ab, Sum (Unit, Unit)), (b, Unit)) ->
      (* a + b, b *)
      Righto ((ab, Sum (Unit, Unit)), (b, Unit))
  | Righto ((ab, abt), (b, bt)) ->
      (* a + b, b *)
      let abtc = compile_adt abt in
      let[@warning "-8"] (Prod (_, vt)) = abtc in
      (* get the compiled child type *)
      Fresh
        ( vt,
          Fresh
            ( bool_adt,
              Conj
                ( Conj
                    ( coerced_unify (1, vt) (b + 2, compile_adt bt),
                      Pairo ((ab + 2, abtc), (0, bool_adt), (1, vt)) ),
                  falseo (0, bool_adt) ) ) )
  | Pairo ((ab, abt), (a, _at), (b, _bt)) ->
      (* a * b, a, b *)
      let abtc = compile_adt abt in
      let[@warning "-8"] (Prod (atc, btc)) = abtc in
      Pairo ((ab, abtc), (a, atc), (b, btc))
  | Factor x -> Factor x

let enforce_arg_types (cts : adt list) (ots : adt list) : 'elt sk =
  let enforce_exps =
    List.map2 enforce_var_type (List.mapi (fun i t -> (i, t)) cts) ots
  in
  conj enforce_exps

let compile_rel (r : 'elt rel) : 'elt rel =
  let cargs = List.map compile_adt r.args in
  {
    name = r.name;
    args = cargs;
    body = Conj (enforce_arg_types cargs r.args, compile_sk r.body);
  }

let compile_sk_prgm (p : 'elt sk_prgm) : 'elt sk_prgm = List.map compile_rel p
