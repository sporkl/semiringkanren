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
  let _, vt = v in
  match (vt, ot) with
  | Unit, Unit -> Succeed
  | Sum (Unit, Unit), Sum (Unit, Unit) -> Succeed
  | Sum (Unit, Unit), Unit -> trueo v
  | Prod (Sum (Unit, Unit), wt), Sum (at, bt) ->
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let w = (gensym ~s: "w" (), wt) in
      Fresh
        ( tag,
          Fresh
            ( w,
              Conj
                ( Pairo (v, tag, w),
                  Disj
                    ( Conj (trueo tag, enforce_var_type w at),
                      Conj (falseo tag, enforce_var_type w bt)
                    ) ) ) )
  | Prod (xt, yt), Unit ->
      let x = (gensym ~s:"x" (), xt) in
      let y = (gensym ~s:"y" (), yt) in
      Fresh
        ( x,
          Fresh
            ( y,
              Conj
                ( Pairo (v, x, y),
                  Conj
                    ( enforce_var_type x Unit,
                      enforce_var_type y Unit ) ) ) )
  | Prod (xt, yt), Prod (at, bt) ->
      let x = (gensym ~s:"x" (), xt) in
      let y = (gensym ~s:"y" (), yt) in
      Fresh
        ( x,
          Fresh
            ( y,
              Conj
                ( Pairo (v, x, y),
                  Conj (enforce_var_type x at, enforce_var_type y bt)
                ) ) )
  | _ -> invalid_arg "Var has improperly compiled type!"

let rec count_adt_bools (t : adt) : int =
  match t with
  | Unit -> 0
  | Sum (Unit, Unit) -> 1
  | Prod (at, bt) -> count_adt_bools at + count_adt_bools bt
  | _ -> invalid_arg "passed type must be compiled"

(* assumes both source and target are (potentially different) compiled versions *)
(* generates code so that they both hold the same value *)
let coerced_unify (_a : var) (_b : var) =
  assert false (* TODO: reimplement *)

let rec compile_sk (e : 'elt sk) : 'elt sk =
  match e with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (a, b) -> Conj (compile_sk a, compile_sk b)
  | Disj (a, b) -> Disj (compile_sk a, compile_sk b)
  | Fresh ((var, t), exp) ->
      let v = (var, compile_adt t) in
      Fresh ( v,
        Conj (
          enforce_var_type v t,
          compile_sk exp))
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
      let v = (gensym ~s:"v" (), vt) in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let ac = (a, compile_adt at) in
      let abc = (ab, abtc) in
      (* get the compiled child type *)
      Fresh
        ( v,
          Fresh
            ( tag,
              Conj
                ( Conj
                    ( coerced_unify v ac,
                      Pairo (abc, tag, v) ),
                  trueo tag ) ) )
  | Righto ((ab, Sum (Unit, Unit)), (b, Unit)) ->
      (* a + b, b *)
      Righto ((ab, Sum (Unit, Unit)), (b, Unit))
  | Righto ((ab, abt), (b, bt)) ->
      (* a + b, b *)
      let abtc = compile_adt abt in
      let[@warning "-8"] (Prod (_, vt)) = abtc in
      let v = (gensym ~s:"v" (), vt) in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let bc = (b, compile_adt bt) in
      let abc = (ab, abtc) in
      (* get the compiled child type *)
      Fresh
        ( v,
          Fresh
            ( tag,
              Conj
                ( Conj
                    ( coerced_unify v bc,
                      Pairo (abc, tag, v) ),
                  falseo tag ) ) )
  | Pairo ((ab, abt), (a, _at), (b, _bt)) ->
      (* a * b, a, b *)
      let abtc = compile_adt abt in
      let[@warning "-8"] (Prod (atc, btc)) = abtc in
      Pairo ((ab, abtc), (a, atc), (b, btc))
  | Factor x -> Factor x

let enforce_arg_types (args : var list) (ots : adt list) : 'elt sk =
  let enforce_exps =
    List.map2 enforce_var_type args ots
  in
  conj enforce_exps

let compile_rel (r : 'elt rel) : 'elt rel =
  let cargs = List.map (fun (var, t) -> (var, compile_adt t)) r.args in
  {
    name = r.name;
    args = cargs;
    body = Conj (enforce_arg_types cargs (List.map snd r.args), compile_sk r.body);
  }

let compile_sk_prgm (p : 'elt sk_prgm) : 'elt sk_prgm = List.map compile_rel p
