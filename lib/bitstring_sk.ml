open Sk

let rec compile_adt (t : adt) : adt =
  match t with
  | Unit -> Unit
  | Sum (Unit, Unit) -> Sum (Unit, Unit) (* bools still allowed *)
  | Sum (x, y) ->
      let xc = compile_adt x in
      let yc = compile_adt y in
      (* find bigger type *)
      let c = if adt_size xc > adt_size yc then xc else yc in
      (* put a tag in front of it *)
      Prod (bool_adt, c)
  | Prod (x, y) -> Prod (compile_adt x, compile_adt y)
  | TVar _ -> invalid_arg "compile_adt does not support TVar!"

let rec adt_values (t : adt) : adv list =
  match t with
  | Unit -> [Sole]
  | Sum (a, b) -> 
      let a_vals = List.map (fun x -> Left x) (adt_values a) in
      let b_vals = List.map (fun x -> Right x) (adt_values b) in
      a_vals @ b_vals
  | Prod (a, b) ->
      List.flatten (List.map (fun x -> List.map (fun y -> Pair (x, y)) (adt_values b)) (adt_values a))
  | TVar _ -> invalid_arg "adt_values does not support TVar!"

(* takes a compiled adv without variables, and returns a list of the boolean values in order *)
let rec extract_nonvar_compiled_adv_bools (v : adv) : bool list =
  match v with
  | Sole -> []
  | Left Sole -> [false]
  | Right Sole -> [true]
  | Pair (x, y) -> (extract_nonvar_compiled_adv_bools x) @ (extract_nonvar_compiled_adv_bools y)
  | Var _ -> invalid_arg "adv must not contain a variable!"
  | Left _ | Right _ -> invalid_arg "adv must be compiled!"

(* takes a list of boolean values, and a compiled adt, and fits the bool into the adt (unused parts become false). returns adv and list of remaining bools *)
let rec coerce_nonvar_compiled_adv_help (bs : bool list) (t : adt) : adv * bool list =
  match t, bs with
  | Unit, _ -> Sole, bs
  | Sum (Unit, Unit), false :: rest_bs -> Left Sole, rest_bs
  | Sum (Unit, Unit), true :: rest_bs -> Right Sole, rest_bs
  | Sum (Unit, Unit), [] -> Left Sole, []
  | Prod (xt, yt), _ ->
      let coerce_x, bs1 = coerce_nonvar_compiled_adv_help bs xt in
      let coerce_y, bs2 = coerce_nonvar_compiled_adv_help bs1 yt in
      Pair (coerce_x, coerce_y), bs2
  | Sum (_, _), _ -> invalid_arg "adt must be compiled!"
  | TVar _, _ -> invalid_arg "coerce_nonvar_compiled_adv_help does not support TVar!"

(* takes a compiled adv without variables, and a compiled adt, and coerces the val unto the type *)
(* assumes |t| >= |v|, but if |v| > |t| then I _think_ it should decoerce (ignores bools not in original type) *)
let coerce_nonvar_compiled_adv (v : adv) (t : adt) : adv =
  let bools = extract_nonvar_compiled_adv_bools v in
  fst (coerce_nonvar_compiled_adv_help bools t)

(* takes a nonvar adv, and it's type, and returns a compiled nonvar adv corresponding to the compiled type *)
let rec compile_nonvar_adv (v : adv) (t : adt) : adv =
  match v, t with
  | Sole, Unit -> Sole
  | Left Sole, Sum (Unit, Unit) -> Left Sole
  | Right Sole, Sum (Unit, Unit) -> Right Sole
  | Left x, Sum (xt, _yt) ->
      let comp_x = compile_nonvar_adv x xt in
      let[@warning "-8"] Prod (_tag_t, payload_t) = compile_adt t in
      let coerce_x = coerce_nonvar_compiled_adv comp_x payload_t in
      Pair (Left Sole, coerce_x)
  | Right y, Sum (_xt, yt) -> 
      let comp_y = compile_nonvar_adv y yt in
      let[@warning "-8"] Prod (_tag_t, payload_t) = compile_adt t in
      let coerce_y = coerce_nonvar_compiled_adv comp_y payload_t in
      Pair (Right Sole, coerce_y)
  | Pair (x, y), Prod (xt, yt) -> Pair (compile_nonvar_adv x xt, compile_nonvar_adv y yt)
  | Var _, _ -> invalid_arg "adv must not contain var!"
  | _, TVar _ -> invalid_arg "TVar not supported!"
  | _ -> invalid_arg "adv and adt do not match!"

(* takes a compiled adv, it's decompiled target type, and reconstructs adv of orig type *)
let rec decompile_compiled_nonvar_adv (v : adv) (t : adt) : adv =
  match v, t with
  | Sole, Unit -> Sole
  | Left Sole, Sum (Unit, Unit) -> Left Sole
  | Right Sole, Sum (Unit, Unit) -> Right Sole
  | Pair (Left Sole, payload_x), Sum (xt, _yt) ->
      (* does this approach work? mostly worred about decoerce_x *)
      let comp_xt = compile_adt xt in
      let decoerce_x = coerce_nonvar_compiled_adv payload_x comp_xt in
      Left (decompile_compiled_nonvar_adv decoerce_x xt)
  | Pair (Right Sole, payload_y), Sum (_xt, yt) ->
      (* does this approach work? mostly worred about decoerce_y *)
      let comp_yt = compile_adt yt in
      let decoerce_y = coerce_nonvar_compiled_adv payload_y comp_yt in
      Right (decompile_compiled_nonvar_adv decoerce_y yt)
  | Pair (x, y), Prod (xt, yt) ->
      Pair (decompile_compiled_nonvar_adv x xt, decompile_compiled_nonvar_adv y yt)
  | Var _, _ -> invalid_arg "adv must not contain var!"
  | _, TVar _ -> invalid_arg "tvar not supported!"
  | _ -> invalid_arg "compiled adv and adt do not match!"

(* takes a var (string * adt), and returns an sk that enforces valid values for compiled var *)
let rec enforce_var_type (v : var) : 'elt sk =
  let vn, vt = v in
  let comp_vt = compile_adt vt in
  match vt, comp_vt with
  | Unit, Unit -> Succeed
  | Sum (Unit, Unit), Sum (Unit, Unit) -> Succeed
  | Sum (_xt, _yt), Prod (_tag_t, _payload_t) ->
      (* this could probably be more optimal when xt or yt contain a prod *)
      let vals = adt_values vt in
      let vals_comp = List.map (fun x -> compile_nonvar_adv x vt) vals in
      disj (List.map (fun x -> Eqo (Var (vn, comp_vt), x)) vals_comp)
  | Prod (xt, yt), Prod (comp_xt, comp_yt) ->
      let xn = gensym ~s:"evt_x" () in
      let yn = gensym ~s:"evt_y" () in
      Fresh ((xn, comp_xt),
        Fresh ((yn, comp_yt),
          Conj (
            Eqo (Var (vn, comp_vt), Pair (Var (xn, comp_xt), Var (yn, comp_yt))),
            Conj (enforce_var_type (xn, xt), enforce_var_type (yn, yt)))))
  | _, TVar _ -> invalid_arg "TVar not supported!"
  | _ -> failwith "Somehow variable type and compiled type are not compatible?"

(* takes a (compiled) adt and a list of boolean vars, and creates an adv using the bool vars matching the type *)
let rec bool_var_adv_of_comp_adt (t : adt) (bs : var list) : adv * var list =
  match t with
  | Unit -> Sole, bs
  | Sum (Unit, Unit) -> Var (List.hd bs), (List.tl bs)
  | Sum _ -> invalid_arg "adt must be compiled!"
  | Prod (xt, yt) ->
      let x, bs1 = bool_var_adv_of_comp_adt xt bs in
      let y, bs2 = bool_var_adv_of_comp_adt yt bs1 in
      Pair (x, y), bs2
  | TVar _ -> invalid_arg "TVar not supported!"

(* takes an adv and a list of bools, and unifies bools within the adv with the list of bools, in depth-first left->right order *)
let rec unify_bool_vars (value : adv) (bool_vars : var list) : 'elt sk * var list =
  match value, bool_vars with
  | _, [] -> Succeed, []
  | Sole, bs -> Succeed, bs
  | Left Sole, b :: bs -> falseo (Var b), bs
  | Right Sole, b :: bs -> trueo (Var b), bs
  | Left _, _ -> invalid_arg "adv must be compiled!"
  | Right _, _ -> invalid_arg "adv must be compiled!"
  | Pair (x, y), bs ->
      let unify_bools_x, bs1 = unify_bool_vars x bs in
      let unify_bools_y, bs2 = unify_bool_vars y bs1 in
      Conj (unify_bools_x, unify_bools_y), bs2
  | Var (vn, vt), bs ->
      let bool_var_adv, bs1 = bool_var_adv_of_comp_adt vt bs in
      Eqo (Var (vn, vt), bool_var_adv), bs1

(* counts the number of boolean vals held by a compiled adt *)
let rec count_comp_adt_bools (t : adt) : int =
  match t with
  | Unit -> 0
  | Sum (Unit, Unit) -> 1
  | Sum _ -> invalid_arg "adt must be compiled!"
  | Prod (xt, yt) -> (count_comp_adt_bools xt) + (count_comp_adt_bools yt)
  | TVar _ -> invalid_arg "TVar not supported!"

(* counts the number of boolean vals held by a compiled adv *)
let rec count_comp_adv_bools (v : adv) : int =
  match v with
  | Sole -> 0
  | Left Sole -> 1
  | Right Sole -> 1
  | Left _ -> invalid_arg "adv must be compiled!"
  | Right _ -> invalid_arg "adv must be compiled!"
  | Pair (x, y) -> (count_comp_adv_bools x) + (count_comp_adv_bools y)
  | Var (_vn, vt) -> count_comp_adt_bools vt

(* takes two (compiled) advs of (potentially) different shapes, generates code to coerces them to hold isomorphic values *)
let coerce_eqo (x : adv) (y : adv) : 'elt sk =
  (* might be possible to use min with smarter bool_var_adv_of_comp_adt *)
  let num_bools = max (count_comp_adv_bools x) (count_comp_adv_bools y) in
  let bool_vars = List.init num_bools (fun _ -> gensym ~s:"bool" (), bool_adt) in
  let unify_bools_x, _ = unify_bool_vars x bool_vars in
  let unify_bools_y, _ = unify_bool_vars y bool_vars in
  create_freshes bool_vars (Conj (unify_bools_x, unify_bools_y))

(* gens code to compile adv v of (uncompiled) type vt and puts result in outvar (compiled type) *)
let rec gen_compile_adv (v : adv) (vt : adt) (outvar : var) : 'elt sk =
  match v, vt with
  | Sole, Unit -> Eqo (Var outvar, Sole)
  | Left Sole, Sum (Unit, Unit) -> Eqo (Var outvar, Left Sole)
  | Right Sole, Sum (Unit, Unit) -> Eqo (Var outvar, Right Sole)
  | Left x, Sum (xt, _yt) ->
      let comp_x = gensym ~s:"x" (), compile_adt xt in
      Fresh (comp_x,
        Conj (
          gen_compile_adv x xt comp_x,
          coerce_eqo (Pair (Left Sole, Var comp_x)) (Var outvar)))
  | Right y, Sum (_xt, yt) -> 
      let comp_y = gensym ~s:"y" (), compile_adt yt in
      Fresh (comp_y,
        Conj (
          gen_compile_adv y yt comp_y,
          coerce_eqo (Pair (Right Sole, Var comp_y)) (Var outvar)))
  | Pair (x, y), Prod (xt, yt) ->
      let comp_x = gensym ~s:"x" (), compile_adt xt in
      let comp_y = gensym ~s:"y" (), compile_adt yt in
      Fresh (comp_x,
        Fresh (comp_y,
          Conj (
            Conj (
              gen_compile_adv x xt comp_x,
              gen_compile_adv y yt comp_y ),
            Eqo (Var outvar, Pair (Var comp_x, Var comp_y)))))
  | Var (xn, xt), _ ->
      Eqo (Var outvar, Var (xn, compile_adt xt))
  | _, TVar _ -> invalid_arg "TVar not supported!"
  | _ -> invalid_arg "adv and adt do not match!"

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
  | Var (x, xt), y ->
      let comp_xt = compile_adt xt in
      gen_compile_adv y xt (x, comp_xt)
  | x, Var (y, yt) ->
      let comp_yt = compile_adt yt in
      gen_compile_adv x yt (y, comp_yt)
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
  | Var (x, xt), y ->
      let comp_xt = compile_adt xt in
      let comp_y = gensym ~s:"cy" (), comp_xt in
      Fresh (comp_y,
        Conj (
          gen_compile_adv y xt comp_y,
          Neqo (Var (x, comp_xt), Var comp_y)))
  | x, Var (y, yt) ->
      let comp_yt = compile_adt yt in
      let comp_x = gensym ~s:"cx" (), comp_yt in
      Fresh (comp_x,
        Conj (
          gen_compile_adv x yt comp_x,
          Neqo (Var (y, comp_yt), Var comp_x)))
  | _ -> Succeed

let rec map3 f x_list y_list z_list =
  match x_list, y_list, z_list with
  | [], [], [] -> []
  | x :: xs, y :: ys, z :: zs -> (f x y z) :: (map3 f xs ys zs)
  | _ -> invalid_arg "List lengths must match!"

(* takes an uncompiled sk and list of uncompiled rels, and returns the compiled sk *)
let rec compile_sk (e : 'elt sk) (rels : 'elt rel list) : 'elt sk =
  match e with
  | Succeed -> Succeed
  | Fail -> Fail
  | Conj (a, b) -> Conj (compile_sk a rels, compile_sk b rels)
  | Disj (a, b) -> Disj (compile_sk a rels, compile_sk b rels)
  | Fresh ((var, t), exp) ->
      let comp_t = compile_adt t in
      Fresh ((var, comp_t), Conj (enforce_var_type (var, t), compile_sk exp rels))
  | Rel (name, args) ->
      let called_rel = List.find (fun r -> r.name = name) rels in
      let arg_ts = List.map snd called_rel.args in
      let comp_arg_ts = List.map compile_adt arg_ts in
      let vars_to_pass = List.map (fun t -> (gensym ~s:"carg" (), t)) comp_arg_ts in
      let advs_to_pass = List.map (fun v -> Var v) vars_to_pass in
      let prep_vars = conj (map3 gen_compile_adv args arg_ts vars_to_pass) in
      create_freshes vars_to_pass (Conj ( prep_vars, Rel (name, advs_to_pass) ))
  | Eqo (a, b) -> compile_eqo a b
  | Neqo (a, b) -> compile_neqo a b
  | Factor x -> Factor x

let enforce_arg_types (args : var list) : 'elt sk =
  let enforce_exps = List.map enforce_var_type args in
  conj enforce_exps

(* takes uncompiled rel and list of uncompiled rels, and returns compiled rel *)
let compile_rel (r : 'elt rel) (rels : 'elt rel list) : 'elt rel =
  let cargs = List.map (fun (var, t) -> (var, compile_adt t)) r.args in
  {
    name = r.name;
    args = cargs;
    body =
      Conj (enforce_arg_types r.args, compile_sk r.body rels);
  }

let compile_sk_prgm (prgm : 'elt sk_prgm) : 'elt sk_prgm =
  (* let comp_poly_prgm = prgm in *)
  let comp_poly_prgm = Polymorphic_sk.compile_polymorphic_sk_prgm prgm in
  List.map (Fun.flip compile_rel comp_poly_prgm) comp_poly_prgm


