module Make (SA : Semiring_array.S) = struct
  open Sk

  (* TYPES *)

  type sk = SA.elt Sk.sk
  type rel = SA.elt Sk.rel
  type sk_prgm = SA.elt Sk.sk_prgm
  type comp_rel = { name : string; args : var list; body : SA.arr }
  type comp_sk_prgm = comp_rel list

  (* HELPER FUNCTIONS *)

  (* zeros and ones *)
  let zeros shp = SA.init shp (Fun.const SA.zero)
  let ones shp = SA.init shp (Fun.const SA.one)

  (* corresponding tensor shape of a list of adSA *)
  let shape_of_env env =
    Array.of_list @@ List.map (fun x -> Sk.adt_size (snd x)) env

  (* like kronecker product, but tensor-shaped *)
  let tensor_prod (a : SA.arr) (b : SA.arr) : SA.arr =
    let a_shape = SA.shape a in
    let b_shape = SA.shape b in
    let a_rank = Array.length a_shape in
    let b_rank = Array.length b_shape in
    let a_good_rank =
      SA.reshape a (Array.append a_shape (Array.init b_rank (Fun.const 1)))
    in
    let b_good_rank =
      SA.reshape b (Array.append (Array.init a_rank (Fun.const 1)) b_shape)
    in
    SA.mul a_good_rank b_good_rank

  (* kronecker product of vectors *)
  let vec_kron_prod a b = SA.reshape (tensor_prod a b) [| -1 |]

  (* kronecker sum of vectors *)
  let vec_kron_sum a b = SA.concat_horizontal a b

  (* zero vector of length s with 1 at position n *)
  let rec unit_basis s n =
    match (s, n) with
    | 0, _ -> zeros [| 0 |]
    | _ss, 0 -> vec_kron_sum (ones [| 1 |]) (unit_basis (s - 1) (n - 1))
    | _ss, _sn -> vec_kron_sum (zeros [| 1 |]) (unit_basis (s - 1) (n - 1))

  (* vectors corresponding to true_adv and false_adv *)
  let true_vec = unit_basis 2 0
  let false_vec = unit_basis 2 1

  (* EVALUATION *)

  let rec adv_of_arr_idx (n : int) (t : adt) : adv =
    match t with
    | Unit -> Sole
    | Sum (lt, rt) ->
        let lts = adt_size lt in
        if n < lts then Left (adv_of_arr_idx n lt)
        else Right (adv_of_arr_idx (n - lts) rt)
    | Prod (lt, rt) ->
        let rts = adt_size rt in
        let ln = n / rts in
        let rn = n mod rts in
        Pair (adv_of_arr_idx ln lt, adv_of_arr_idx rn rt)
    | TVar _ -> invalid_arg "array_sk does not support TVars!"

  let rec advs_eq_at_env_idx (a : adv) (b : adv) (env : var list)
      (idx : int array) : bool =
    (* recurse down advs, reifying vars into concrete vals using idx *)
    match (a, b) with
    (* easy base cases *)
    | Sole, Sole -> true
    | Left x, Left y -> advs_eq_at_env_idx x y env idx
    | Right x, Right y -> advs_eq_at_env_idx x y env idx
    | Pair (xl, xr), Pair (yl, yr) ->
        advs_eq_at_env_idx xl yl env idx && advs_eq_at_env_idx xr yr env idx
    | Var x, Var y when x = y -> true
    (* unifying var with something else *)
    | Var (_x, Unit), Sole -> true
    | Var (x, Sum (lt, rt)), Left l ->
        let xt = Sum (lt, rt) in
        let x_idx =
          Option.get (List.find_index (fun var -> var = (x, xt)) env)
        in
        let x_val = adv_of_arr_idx idx.(x_idx) xt in
        advs_eq_at_env_idx x_val (Left l) env idx
    | Var (x, Sum (lt, rt)), Right r ->
        let xt = Sum (lt, rt) in
        let x_idx =
          Option.get (List.find_index (fun var -> var = (x, xt)) env)
        in
        let x_val = adv_of_arr_idx idx.(x_idx) xt in
        advs_eq_at_env_idx x_val (Right r) env idx
    | Var (x, Prod (lt, rt)), Pair (l, r) ->
        let xt = Prod (lt, rt) in
        let x_idx =
          Option.get (List.find_index (fun var -> var = (x, xt)) env)
        in
        let x_val = adv_of_arr_idx idx.(x_idx) xt in
        advs_eq_at_env_idx x_val (Pair (l, r)) env idx
    | Var (x, xt), Var (y, yt) when xt = yt ->
        let x_idx =
          Option.get (List.find_index (fun var -> var = (x, xt)) env)
        in
        let x_val = adv_of_arr_idx idx.(x_idx) xt in
        let y_idx =
          Option.get (List.find_index (fun var -> var = (y, yt)) env)
        in
        let y_val = adv_of_arr_idx idx.(y_idx) yt in
        advs_eq_at_env_idx x_val y_val env idx
    | x, Var y ->
        (* swap args so don't need to duplicate cases *)
        advs_eq_at_env_idx (Var y) x env idx
    | _ -> false (* otherwise, false *)

  let unify_advs (a : adv) (b : adv) (env : var list) ?(zero = SA.zero)
      ?(one = SA.one) () =
    SA.init (shape_of_env env) (fun idx ->
        if advs_eq_at_env_idx a b env idx then one else zero)

  (* evaluate a sk expression by turn into a tensor *)
  let rec eval_sk (exp : sk) (env : var list) (rels : comp_rel list) : SA.arr =
    match exp with
    | Succeed ->
        (* all-one tensor w/ env shape *)
        ones (shape_of_env env)
    | Fail ->
        (* all-zero tensor w/ env shape *)
        zeros (shape_of_env env)
    | Conj (e1, e2) ->
        (* element-wise multiplication *)
        SA.mul (eval_sk e1 env rels) (eval_sk e2 env rels)
    | Disj (e1, e2) ->
        (* element-wise addition *)
        SA.add (eval_sk e1 env rels) (eval_sk e2 env rels)
    | Fresh (vt, body) ->
        (* evaluate body with new variable in environment *)
        let body_res = eval_sk body (vt :: env) rels in
        (* sum over the variable (designed to be axis 0) *)
        SA.sum 0 body_res
    | Rel (name, args) ->
        (* find the rel *)
        let rel = List.find (fun r -> r.name = name) rels in
        (* new names for rel inner args *)
        let inner_args =
          List.map (fun (_argn, argt) -> (gensym ~s:"arg" (), argt)) rel.args
        in
        (* add the inner args to the environment *)
        let args_and_env = inner_args @ env in
        (* unify the internal rel args and the variables they're called with *)
        let unify_args_tensor =
          eval_sk
            (conj
               (List.map2 (fun inner_arg arg -> Eqo (Var inner_arg, arg)) inner_args args))
            args_and_env rels
        in
        (* expand the called rel tensor to fit the current env *)
        let expanded_rel_tensor =
          tensor_prod rel.body (ones (shape_of_env env))
        in
        (* construct the full tensor with everything properly unified and computed *)
        let unified_computed_tensor =
          SA.mul unify_args_tensor expanded_rel_tensor
        in
        (* sum over the called rel args *)
        List.fold_left
          (fun res_tensor _ -> SA.sum 0 res_tensor)
          unified_computed_tensor args
    | Eqo (a, b) ->
        (* unify a and b *)
        unify_advs a b env ()
    | Neqo (a, b) ->
        (* deunify a and b; like unification but with succeed/fail values swapped *)
        unify_advs a b env ~zero:SA.one ~one:SA.zero ()
    | Factor w -> SA.(smul w (ones (shape_of_env env)))

  let eval_rel (r : rel) (rels : comp_rel list) : comp_rel =
    { name = r.name; args = r.args; body = eval_sk r.body r.args rels }

  let rec eval_sk_prgm_help (prgm : rel list) (prev_comp : comp_rel list) =
    let comp = List.map (fun r -> eval_rel r prev_comp) prgm in
    (* print_endline "----------------------------"; *)
    (* List.iter (fun r -> print_endline r.name; SA.print r.body; print_endline "") comp; *)
    if comp = prev_comp then comp else eval_sk_prgm_help prgm comp

  let rec fold_array_range (f : 'acc -> int array -> 'acc) (acc : 'acc)
      (range : int array) : 'acc =
    match range with
    | [||] -> f acc range
    | _ -> (
        match range.(0) with
        | 0 -> acc
        | x ->
            let with_x =
              fold_array_range
                (fun facc fidx -> f facc (Array.append [| x - 1 |] fidx))
                acc
                (Array.sub range 1 (Array.length range - 1))
            in
            fold_array_range f with_x
              (Array.append
                 [| x - 1 |]
                 (Array.sub range 1 (Array.length range - 1))))

  let advs_of_comp_rel (cr : comp_rel) : (SA.elt * adv list) list =
    fold_array_range
      (fun acc idx ->
        let w = SA.get idx cr.body in
        if w = SA.zero then acc
        else
          ( w,
            List.map2 adv_of_arr_idx (Array.to_list idx) (List.map snd cr.args)
          )
          :: acc)
      [] (SA.shape cr.body)

  let eval_sk_prgm (prgm : rel list) : comp_rel list =
    (* let comp_poly_prgm = prgm in *)
    let comp_poly_prgm = Polymorphic_sk.compile_polymorphic_sk_prgm prgm in
    let init_comp_rels =
      List.map
        (fun (r : rel) ->
          { name = r.name; args = r.args; body = zeros (shape_of_env r.args) })
        comp_poly_prgm
    in
    eval_sk_prgm_help comp_poly_prgm init_comp_rels

  let eval_sk_prgm_maino (prgm : rel list) =
    List.find (fun r -> r.name = "maino") (eval_sk_prgm prgm)
    |> advs_of_comp_rel
end
