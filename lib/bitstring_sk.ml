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
  | Var (v, _vt), _ -> Var (v, ct) (* is this right? *)
  | _ ->
      invalid_arg "Either value and type don't match, or invalid compiled type"

let compile_adv v t = compile_adv_help v (compile_adt t)

(* takes compiled adv and pre-compilation type *)
let rec decompile_adv (v : adv) (t : adt) : adv =
  match (v, t) with
  | _, Unit -> Sole
  | Left Sole, Sum (Unit, Unit) -> Left Sole
  | Right Sole, Sum (Unit, Unit) -> Right Sole
  | Pair (Left Sole, d), Sum (at, _dt) -> Left (decompile_adv d at)
  | Pair (Right Sole, d), Sum (_at, dt) -> Right (decompile_adv d dt)
  | Pair (a, d), Prod (at, dt) -> Pair (decompile_adv a at, decompile_adv d dt)
  | _ -> invalid_arg "decompile_adv: something went wrong"

(* variable (of compiled type) and original type, ensures only inhabits valid values *)
let rec enforce_var_type (v : var) (ot : adt) =
  let _, vt = v in
  match (vt, ot) with
  | Unit, Unit -> Succeed
  | Sum (Unit, Unit), Sum (Unit, Unit) -> Succeed
  | Sum (Unit, Unit), Unit -> trueo (Var v)
  | Prod (Sum (Unit, Unit), wt), Sum (at, bt) ->
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let w = (gensym ~s:"w" (), wt) in
      Fresh
        ( tag,
          Fresh
            ( w,
              Conj
                ( pairo (Var v) (Var tag) (Var w),
                  Disj
                    ( Conj (trueo (Var tag), enforce_var_type w at),
                      Conj (falseo (Var tag), enforce_var_type w bt) ) ) ) )
  | Prod (xt, yt), Unit ->
      let x = (gensym ~s:"x" (), xt) in
      let y = (gensym ~s:"y" (), yt) in
      Fresh
        ( x,
          Fresh
            ( y,
              Conj
                ( pairo (Var v) (Var x) (Var y),
                  Conj (enforce_var_type x Unit, enforce_var_type y Unit) ) ) )
  | Prod (xt, yt), Prod (at, bt) ->
      let x = (gensym ~s:"x" (), xt) in
      let y = (gensym ~s:"y" (), yt) in
      Fresh
        ( x,
          Fresh
            ( y,
              Conj
                ( pairo (Var v) (Var x) (Var y),
                  Conj (enforce_var_type x at, enforce_var_type y bt) ) ) )
  | _ -> invalid_arg "Var has improperly compiled type!"

let rec count_adt_bools (t : adt) : int =
  match t with
  | Unit -> 0
  | Sum (Unit, Unit) -> 1
  | Prod (at, bt) -> count_adt_bools at + count_adt_bools bt
  | _ -> invalid_arg "passed type must be compiled"

(* assumes both source and target are (potentially different) compiled versions *)
(* generates code so that they both hold the same value *)
let coerced_eqo (_a : adv) (_b : adv) = assert false (* TODO: reimplement *)
let coerced_neqo (_a : adv) (_b : adv) = assert false (* TODO: implement *)

(* compiles an eqo so that only variables on the left, and only left sole/right sole/satvar-compatible on the right *)
let rec compile_eqo (a : adv) (b : adv) : 'elt sk =
  match (a, b) with
  (* easy cases *)
  | Sole, Sole -> Succeed
  | Left x, Left y -> compile_eqo x y
  | Right x, Right y -> compile_eqo x y
  | Pair (xl, xr), Pair (yl, yr) -> Conj (compile_eqo xl yl, compile_eqo xr yr)
  | Var (x, xt), Var (y, yt) when xt = yt ->
      let ct = compile_adt xt in
      Eqo (Var (x, ct), Var (y, ct))
  (* cases involving one var *)
  | Var (_v, Unit), Sole -> Succeed
  | Var (v, Sum (lvt, rvt)), Left y ->
      (* compile the variable type *)
      let vt = Sum (lvt, rvt) in
      let ct = compile_adt vt in
      (* extract the body type *)
      let[@warning "-8"] (Prod (_, cbt)) = ct in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let b = (gensym ~s:"b" (), cbt) in
      let cy = compile_adv y cbt in
      Fresh
        ( tag,
          Fresh
            ( b,
              Conj
                ( pairo (Var (v, ct)) (Var tag) (Var b),
                  Conj (falseo (Var tag), coerced_eqo (Var b) cy) ) ) )
  | Var (v, Sum (lvt, rvt)), Right y ->
      (* compile the variable type *)
      let vt = Sum (lvt, rvt) in
      let ct = compile_adt vt in
      (* extract the body type *)
      let[@warning "-8"] (Prod (_, cbt)) = ct in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let b = (gensym ~s:"b" (), cbt) in
      let cy = compile_adv y cbt in
      Fresh
        ( tag,
          Fresh
            ( b,
              Conj
                ( pairo (Var (v, ct)) (Var tag) (Var b),
                  Conj (trueo (Var tag), coerced_eqo (Var b) cy) ) ) )
  | Var (v, Prod (lvt, rvt)), Pair (l, r) ->
      (* compile the variable type *)
      let vt = Prod (lvt, rvt) in
      let cvt = compile_adt vt in
      let[@warning "-8"] (Prod (clvt, crvt)) = cvt in
      pairo (Var (v, cvt)) (compile_adv l clvt) (compile_adv r crvt)
  | Var _, _ -> invalid_arg "types do not match up!"
  | x, Var y ->
      compile_eqo (Var y) x (* swap args so don't need to repeat cases *)
  | _ -> Fail

(* compiles an eqo so that only variables on the left, and only left sole/right sole/satvar-compatible on the right *)
(* not 100% confident of this implementation *)
let rec compile_neqo (a : adv) (b : adv) : 'elt sk =
  match (a, b) with
  (* easy cases *)
  | Sole, Sole -> Fail
  | Left x, Left y -> compile_neqo x y
  | Right x, Right y -> compile_neqo x y
  | Pair (xl, xr), Pair (yl, yr) -> Disj (compile_neqo xl yl, compile_neqo xr yr)
  | Var (x, xt), Var (y, yt) when xt = yt ->
      let ct = compile_adt xt in
      Neqo (Var (x, ct), Var (y, ct))
  (* cases involving one var *)
  | Var (_v, Unit), Sole -> Fail
  | Var (v, Sum (lvt, rvt)), Left y ->
      (* compile the variable type *)
      let vt = Sum (lvt, rvt) in
      let ct = compile_adt vt in
      (* extract the body type *)
      let[@warning "-8"] (Prod (_, cbt)) = ct in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let b = (gensym ~s:"b" (), cbt) in
      let cy = compile_adv y cbt in
      Fresh
        ( tag,
          Fresh
            ( b,
              Conj
                ( pairo (Var (v, ct)) (Var tag) (Var b),
                  Disj (trueo (Var tag), coerced_neqo (Var b) cy) ) ) )
  | Var (v, Sum (lvt, rvt)), Right y ->
      (* compile the variable type *)
      let vt = Sum (lvt, rvt) in
      let ct = compile_adt vt in
      (* extract the body type *)
      let[@warning "-8"] (Prod (_, cbt)) = ct in
      let tag = (gensym ~s:"tag" (), bool_adt) in
      let b = (gensym ~s:"b" (), cbt) in
      let cy = compile_adv y cbt in
      Fresh
        ( tag,
          Fresh
            ( b,
              Conj
                ( pairo (Var (v, ct)) (Var tag) (Var b),
                  Disj (falseo (Var tag), coerced_neqo (Var b) cy) ) ) )
  | Var (v, Prod (lvt, rvt)), Pair (l, r) ->
      (* compile the variable type *)
      let vt = Prod (lvt, rvt) in
      let cvt = compile_adt vt in
      let[@warning "-8"] (Prod (clvt, crvt)) = cvt in
      Neqo (Var (v, cvt), Pair (compile_adv l clvt, compile_adv r crvt))
  | Var _, _ -> invalid_arg "types do not match up!"
  | x, Var y ->
      compile_neqo (Var y) x (* swap args so don't need to repeat cases *)
  | _ -> Succeed

let rec compile_sk (e : 'elt sk) : 'elt sk =
  match e with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (a, b) -> Conj (compile_sk a, compile_sk b)
  | Disj (a, b) -> Disj (compile_sk a, compile_sk b)
  | Fresh ((var, t), exp) ->
      let v = (var, compile_adt t) in
      Fresh (v, Conj (enforce_var_type v t, compile_sk exp))
  | Rel (name, args) ->
      Rel (name, List.map (fun (v, vt) -> (v, compile_adt vt)) args)
  | Eqo (a, b) -> compile_eqo a b
  | Neqo (a, b) -> compile_neqo a b
  | Factor x -> Factor x

let enforce_arg_types (args : var list) (ots : adt list) : 'elt sk =
  let enforce_exps = List.map2 enforce_var_type args ots in
  conj enforce_exps

let compile_rel (r : 'elt rel) : 'elt rel =
  let cargs = List.map (fun (var, t) -> (var, compile_adt t)) r.args in
  {
    name = r.name;
    args = cargs;
    body =
      Conj (enforce_arg_types cargs (List.map snd r.args), compile_sk r.body);
  }

let compile_sk_prgm (p : 'elt sk_prgm) : 'elt sk_prgm = List.map compile_rel p
