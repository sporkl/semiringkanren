open Semiringkanren
open Sk

(* examples *)

let ex_basic =
  [
    (* expected: Left Sole *)
    {
      name = "maino";
      args = [ Sum (Unit, Unit) ];
      body =
        Fresh
          ( Unit,
            conj [ Lefto ((1, Sum (Unit, Unit)), (0, Unit)); Soleo (0, Unit) ]
          );
    };
  ]

let ex_basic_res = [ [ Left Sole ] ]

let trueo =
  {
    name = "trueo";
    args = [ bool_adt ];
    body =
      Fresh
        ( Unit,
          conj [ Lefto ((1, Sum (Unit, Unit)), (0, Unit)); Soleo (0, Unit) ] );
  }

let falseo =
  {
    name = "falseo";
    args = [ bool_adt ];
    body =
      Fresh
        ( Unit,
          conj [ Righto ((1, Sum (Unit, Unit)), (0, Unit)); Soleo (0, Unit) ] );
  }

let ex_trueo =
  [
    (* expected: true_adv *)
    trueo;
    {
      name = "maino";
      args = [ bool_adt ];
      body = Rel ("trueo", [ (0, bool_adt) ]);
    };
  ]

let ex_trueo_res = [ [ true_adv ] ]

let ex_true_or_false =
  [
    (* expected: true_adv and false_adv *)
    trueo;
    falseo;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        disj
          [
            Rel ("trueo", [ (0, bool_adt) ]); Rel ("falseo", [ (0, bool_adt) ]);
          ];
    };
  ]

let ex_true_or_false_res = [ [ true_adv ]; [ false_adv ] ]

let ex_true_and_false =
  [
    (* expected: no solution *)
    trueo;
    falseo;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        conj
          [
            Rel ("trueo", [ (0, bool_adt) ]); Rel ("falseo", [ (0, bool_adt) ]);
          ];
    };
  ]

let ex_true_and_false_res = []

let noto =
  {
    (* expects trueo and falseo to also be rels *)
    name = "noto";
    args = [ bool_adt; bool_adt ];
    body =
      disj
        [
          conj
            [
              Rel ("falseo", [ (0, bool_adt) ]); Rel ("trueo", [ (1, bool_adt) ]);
            ];
          conj
            [
              Rel ("trueo", [ (0, bool_adt) ]); Rel ("falseo", [ (1, bool_adt) ]);
            ];
        ];
  }

let sameo =
  {
    (* expects trueo and falseo to also be rels *)
    name = "sameo";
    args = [ bool_adt; bool_adt ];
    body =
      disj
        [
          conj
            [
              Rel ("trueo", [ (0, bool_adt) ]); Rel ("trueo", [ (1, bool_adt) ]);
            ];
          conj
            [
              Rel ("falseo", [ (0, bool_adt) ]);
              Rel ("falseo", [ (1, bool_adt) ]);
            ];
        ];
  }

let ex_noto =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( bool_adt,
            conj
              [
                Rel ("falseo", [ (0, bool_adt) ]);
                Rel ("noto", [ (0, bool_adt); (1, bool_adt) ]);
              ] );
    };
  ]

let ex_noto_res = [ [ true_adv ] ]

let ex_noto_rev =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( bool_adt,
            conj
              [
                Rel ("falseo", [ (0, bool_adt) ]);
                Rel ("noto", [ (1, bool_adt); (0, bool_adt) ]);
              ] );
    };
  ]

let ex_noto_rev_res = [ [ true_adv ] ]

let xoro =
  {
    (* expects trueo, falseo, noto, sameo to be rels *)
    name = "xoro";
    args = [ bool_adt; bool_adt; bool_adt ];
    body =
      disj
        [
          conj
            [
              Rel ("noto", [ (0, bool_adt); (1, bool_adt) ]);
              Rel ("trueo", [ (2, bool_adt) ]);
            ];
          conj
            [
              Rel ("sameo", [ (0, bool_adt); (1, bool_adt) ]);
              Rel ("falseo", [ (2, bool_adt) ]);
            ];
        ];
  }

let ex_xoro =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    sameo;
    xoro;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( bool_adt,
            Fresh
              ( bool_adt,
                conj
                  [
                    Rel ("falseo", [ (1, bool_adt) ]);
                    Rel ("trueo", [ (0, bool_adt) ]);
                    Rel ("xoro", [ (1, bool_adt); (0, bool_adt); (2, bool_adt) ]);
                  ] ) );
    };
  ]

let ex_xoro_res = [ [ true_adv ] ]

let ex_xoro_rev =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    sameo;
    xoro;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( bool_adt,
            Fresh
              ( bool_adt,
                conj
                  [
                    Rel ("falseo", [ (1, bool_adt) ]);
                    Rel ("trueo", [ (0, bool_adt) ]);
                    Rel ("xoro", [ (2, bool_adt); (0, bool_adt); (1, bool_adt) ]);
                  ] ) );
    };
  ]

let ex_xoro_rev_res = [ [ true_adv ] ]

let ex_noto_pair =
  [
    (* expected: Pair (true_adv, false_adv) and Pair (false_adv, true_adv) *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ Prod (bool_adt, bool_adt) ];
      body =
        Fresh
          ( bool_adt,
            Fresh
              ( bool_adt,
                conj
                  [
                    Pairo
                      ( (2, Prod (bool_adt, bool_adt)),
                        (1, bool_adt),
                        (0, bool_adt) );
                    Rel ("noto", [ (1, bool_adt); (0, bool_adt) ]);
                  ] ) );
    };
  ]

let ex_noto_pair_res =
  [ [ Pair (true_adv, false_adv) ]; [ Pair (false_adv, true_adv) ] ]

let ex_pair =
  [
    {
      name = "maino";
      args = [ Prod (bool_adt, bool_adt) ];
      body =
        Fresh
          ( bool_adt,
            Pairo ((1, Prod (bool_adt, bool_adt)), (0, bool_adt), (0, bool_adt))
          );
    };
  ]

let ex_pair_res =
  [ [ Pair (true_adv, true_adv) ]; [ Pair (false_adv, false_adv) ] ]

let succeedo = { name = "succeedo"; args = []; body = Succeed }
let failo = { name = "failo"; args = []; body = Fail }

let ex_succeedo =
  [
    succeedo;
    {
      name = "maino";
      args = [ Prod (bool_adt, bool_adt) ];
      body = Rel ("succeedo", []);
    };
  ]

let ex_succeedo_res =
  [
    [ Pair (true_adv, true_adv) ];
    [ Pair (true_adv, false_adv) ];
    [ Pair (false_adv, true_adv) ];
    [ Pair (false_adv, false_adv) ];
  ]

let ex_no_vars_succeed =
  [
    (* expected: 1 *)
    succeedo;
    { name = "maino"; args = []; body = Rel ("succeedo", []) };
  ]

let ex_no_vars_succeed_res = [ [] ]

let ex_no_vars_fail =
  [
    (* expected: 0 *)
    failo;
    { name = "maino"; args = []; body = Rel ("failo", []) };
  ]

let ex_no_vars_fail_res = []

let ex_multi_vars =
  [
    (* expected: 2 x 2 identity matrix *)
    trueo;
    falseo;
    sameo;
    {
      name = "maino";
      args = [ bool_adt; bool_adt ];
      body = Rel ("sameo", [ (0, bool_adt); (1, bool_adt) ]);
    };
  ]

let ex_multi_vars_res = [ [ true_adv; true_adv ]; [ false_adv; false_adv ] ]

let ex_contra_recursion =
  [
    (* not sure what this should return, depends on how init rels *)
    trueo;
    falseo;
    noto;
    sameo;
    xoro;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( bool_adt,
            Conj
              ( Rel ("maino", [ (0, bool_adt) ]),
                Rel ("noto", [ (0, bool_adt); (1, bool_adt) ]) ) );
    };
  ]

(* TODO: ex_contra_recursion_res *)
let ex_contra_recursion_res = []

let ex_var_has_val_zero =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_has_val (0, nat_adt 3) (nat_adv 3 0);
    };
  ]

let ex_var_has_val_zero_res = [ [ Left Sole ] ]

let ex_var_has_val_one =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_has_val (0, nat_adt 3) (nat_adv 3 1);
    };
  ]

let ex_var_has_val_one_res = [ [ Right (Left Sole) ] ]

let ex_var_has_val_two =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_has_val (0, nat_adt 3) (nat_adv 3 2);
    };
  ]

let ex_var_has_val_two_res = [ [ Right (Right Sole) ] ]

let ex_small_transitive_closure =
  [
    {
      name = "grapho";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        Disj
          ( Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 0),
                var_has_val (1, nat_adt 3) (nat_adv 3 1) ),
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 1),
                var_has_val (1, nat_adt 3) (nat_adv 3 2) ) );
    };
    {
      name = "connecto";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        Disj
          ( Rel ("grapho", [ (0, nat_adt 3); (1, nat_adt 3) ]),
            Fresh
              ( nat_adt 3,
                Conj
                  ( Rel ("connecto", [ (1, nat_adt 3); (0, nat_adt 3) ]),
                    Rel ("connecto", [ (0, nat_adt 3); (2, nat_adt 3) ]) ) ) );
    };
    {
      name = "maino";
      args = [ nat_adt 3; nat_adt 3 ];
      body = Rel ("connecto", [ (0, nat_adt 3); (1, nat_adt 3) ]);
    };
  ]

let ex_small_transitive_closure_res =
  [
    [ nat_adv 3 0; nat_adv 3 1 ];
    [ nat_adv 3 1; nat_adv 3 2 ];
    [ nat_adv 3 0; nat_adv 3 2 ];
  ]

let ex_potential_infinite_loop =
  [ { name = "maino"; args = []; body = Disj (Succeed, Rel ("maino", [])) } ]

let ex_potential_infinite_loop_res = [ [] ]

let ex_small_transitive_closure_loop =
  [
    {
      name = "grapho";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        disj
          [
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 0),
                var_has_val (1, nat_adt 3) (nat_adv 3 1) );
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 1),
                var_has_val (1, nat_adt 3) (nat_adv 3 2) );
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 2),
                var_has_val (1, nat_adt 3) (nat_adv 3 0) );
          ];
    };
    {
      name = "connecto";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        Disj
          ( Rel ("grapho", [ (0, nat_adt 3); (1, nat_adt 3) ]),
            Fresh
              ( nat_adt 3,
                Conj
                  ( Rel ("connecto", [ (1, nat_adt 3); (0, nat_adt 3) ]),
                    Rel ("connecto", [ (0, nat_adt 3); (2, nat_adt 3) ]) ) ) );
    };
    {
      name = "maino";
      args = [ nat_adt 3; nat_adt 3 ];
      body = Rel ("connecto", [ (0, nat_adt 3); (1, nat_adt 3) ]);
    };
  ]

let ex_small_transitive_closure_loop_res =
  [
    [ nat_adv 3 0; nat_adv 3 0 ];
    [ nat_adv 3 0; nat_adv 3 1 ];
    [ nat_adv 3 0; nat_adv 3 2 ];
    [ nat_adv 3 1; nat_adv 3 0 ];
    [ nat_adv 3 1; nat_adv 3 1 ];
    [ nat_adv 3 1; nat_adv 3 2 ];
    [ nat_adv 3 2; nat_adv 3 0 ];
    [ nat_adv 3 2; nat_adv 3 1 ];
    [ nat_adv 3 2; nat_adv 3 2 ];
  ]

let ex_small_transitive_closure_loop_fail =
  [
    {
      name = "grapho";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        disj
          [
            (* 0 and 1 have a loop, 1 is connected to 2 *)
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 0),
                var_has_val (1, nat_adt 3) (nat_adv 3 1) );
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 1),
                var_has_val (1, nat_adt 3) (nat_adv 3 0) );
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 1),
                var_has_val (1, nat_adt 3) (nat_adv 3 2) );
          ];
    };
    {
      name = "connecto";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        Disj
          ( Rel ("grapho", [ (0, nat_adt 3); (1, nat_adt 3) ]),
            Fresh
              ( nat_adt 3,
                Conj
                  ( Rel ("connecto", [ (1, nat_adt 3); (0, nat_adt 3) ]),
                    Rel ("connecto", [ (0, nat_adt 3); (2, nat_adt 3) ]) ) ) );
    };
    {
      name = "maino";
      args = [ nat_adt 3; nat_adt 3 ];
      body =
        (* test if 2 is connected to 0, should fail *)
        Conj
          ( Rel ("connecto", [ (0, nat_adt 3); (1, nat_adt 3) ]),
            Conj
              ( var_has_val (0, nat_adt 3) (nat_adv 3 2),
                var_has_val (1, nat_adt 3) (nat_adv 3 0) ) );
    };
  ]

let ex_small_transitive_closure_loop_fail_res = []

let ex_coin_flip =
  [
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Disj
          ( Conj (Factor 0.5, var_has_val (0, bool_adt) true_adv),
            Conj (Factor 0.5, var_has_val (0, bool_adt) false_adv) );
    };
  ]

let ex_coin_flip_res = [ ([ true_adv ], [ false_adv ]) ]

let ex_infinite_coin_flip =
  [
    {
      name = "maino";
      args = [];
      body = Disj (Factor 0.5, Conj (Factor 0.5, Rel ("maino", [])));
    };
  ]

let ex_infinite_coin_flip_res = []

let ex_var_avoids_val_zero =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_avoids_val (0, nat_adt 3) (nat_adv 3 0);
    };
  ]

let ex_var_avoids_val_zero_res = [ [ nat_adv 3 1 ]; [ nat_adv 3 2 ] ]

let ex_var_avoids_val_one =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_avoids_val (0, nat_adt 3) (nat_adv 3 1);
    };
  ]

let ex_var_avoids_val_one_res = [ [ nat_adv 3 0 ]; [ nat_adv 3 2 ] ]

let ex_var_avoids_val_two =
  [
    {
      name = "maino";
      args = [ nat_adt 3 ];
      body = var_avoids_val (0, nat_adt 3) (nat_adv 3 2);
    };
  ]

let ex_var_avoids_val_two_res = [ [ nat_adv 3 0 ]; [ nat_adv 3 1 ] ]
let ex_var_has_val_zero_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_zero
let ex_var_has_val_zero_comp_res = [ [ Pair (true_adv, true_adv) ] ]
let ex_var_has_val_one_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_one
let ex_var_has_val_one_comp_res = [ [ Pair (false_adv, true_adv) ] ]
let ex_var_has_val_two_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_two
let ex_var_has_val_two_comp_res = [ [ Pair (false_adv, false_adv) ] ]

let ex_small_transitive_closure_comp =
  Bitstring_sk.compile_sk_prgm ex_small_transitive_closure

(* let ex_small_transitive_closure_ex = *)
(*   [ *)
(*     [ nat_adv 3 0; nat_adv 3 1 ]; *)
(*     [ nat_adv 3 1; nat_adv 3 2 ]; *)
(*     [ nat_adv 3 0; nat_adv 3 2 ]; *)
(*   ] *)

let ex_small_transitive_closure_comp_res =
  [
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Right Sole) ];
  ]

let ex_small_transitive_closure_loop_comp =
  Bitstring_sk.compile_sk_prgm ex_small_transitive_closure_loop

let ex_small_transitive_closure_loop_comp_res =
  [
    [ Pair (Left Sole, Left Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Right Sole, Right Sole) ];
  ]

let ex_neqo =
  [
    {
      name = "maino";
      args = [ bool_adt; bool_adt ];
      body = Neqo ((0, bool_adt), (1, bool_adt));
    };
  ]

let ex_neqo_res = [ [ true_adv; false_adv ]; [ false_adv; true_adv ] ]

let ex_neqo_big =
  Bitstring_sk.compile_sk_prgm
    [
      {
        name = "maino";
        args = [ nat_adt 4; nat_adt 4 ];
        body = Neqo ((0, nat_adt 4), (1, nat_adt 4));
      };
    ]

let ex_neqo_big_res =
  [
    [ nat_adv 4 0; nat_adv 4 1 ];
    [ nat_adv 4 0; nat_adv 4 2 ];
    [ nat_adv 4 0; nat_adv 4 3 ];
    [ nat_adv 4 1; nat_adv 4 0 ];
    [ nat_adv 4 1; nat_adv 4 2 ];
    [ nat_adv 4 1; nat_adv 4 3 ];
    [ nat_adv 4 2; nat_adv 4 0 ];
    [ nat_adv 4 2; nat_adv 4 1 ];
    [ nat_adv 4 2; nat_adv 4 3 ];
    [ nat_adv 4 3; nat_adv 4 0 ];
    [ nat_adv 4 3; nat_adv 4 1 ];
    [ nat_adv 4 3; nat_adv 4 2 ];
  ]
  |> List.map (List.map (fun x -> Bitstring_sk.compile_adv x (nat_adt 4)))

let ex_coerced_unify_old =
  [
    falseo;
    {
      name = "maino";
      args = [ bool_adt ];
      body =
        Fresh
          ( Prod (Prod (bool_adt, bool_adt), bool_adt),
            Fresh
              ( Prod (bool_adt, bool_adt),
                Fresh
                  ( Prod (bool_adt, Prod (bool_adt, bool_adt)),
                    Fresh
                      ( Prod (bool_adt, bool_adt),
                        Fresh
                          ( bool_adt,
                            Fresh
                              ( bool_adt,
                                Fresh
                                  ( bool_adt,
                                    conj
                                      [
                                        Pairo
                                          ( ( 4,
                                              Prod
                                                ( Prod (bool_adt, bool_adt),
                                                  bool_adt ) ),
                                            (2, bool_adt),
                                            (3, Prod (bool_adt, bool_adt)) );
                                        Pairo
                                          ( (3, Prod (bool_adt, bool_adt)),
                                            (1, bool_adt),
                                            (0, bool_adt) );
                                        Rel ("falseo", [ (0, bool_adt) ]);
                                        Bitstring_sk.coerced_unify
                                          ( 4,
                                            Prod
                                              ( Prod (bool_adt, bool_adt),
                                                bool_adt ) )
                                          ( 6,
                                            Prod
                                              ( bool_adt,
                                                Prod (bool_adt, bool_adt) ) );
                                        Pairo
                                          ( ( 6,
                                              Prod
                                                ( bool_adt,
                                                  Prod (bool_adt, bool_adt) ) ),
                                            (5, Prod (bool_adt, bool_adt)),
                                            (7, bool_adt) );
                                      ] ) ) ) ) ) ) );
    };
  ]

let ex_coerced_unify_old_res = [ [ false_adv ] ]

let ex_coerced_unify = 
  [ trueo;
    { name = "maino";
      args = [bool_adt];
      body =
        Fresh (Bitstring_sk.compile_adt @@ Sum (Unit, Sum (Unit, Sum (Unit, Unit))),
          Conj (
            Bitstring_sk.compile_sk @@
              Fresh (Unit,
                  Lefto ((1, Sum (Unit, Sum (Unit, Sum (Unit, Unit)))), (0, Unit))),
            Bitstring_sk.coerced_unify
              (1, bool_adt)
              (0, Bitstring_sk.compile_adt @@ Sum (Unit, (Sum (Unit, Sum (Unit, Unit))))) )) }]
          
let ex_coerced_unify_res = [[true_adv]]

let ex_sudoku_4x4 =
  [
    {
      name = "valid_4x4";
      args = [ nat_adt 4; nat_adt 4; nat_adt 4; nat_adt 4 ];
      body =
        conj
          [
            Neqo ((0, nat_adt 4), (1, nat_adt 4));
            Neqo ((0, nat_adt 4), (2, nat_adt 4));
            Neqo ((0, nat_adt 4), (3, nat_adt 4));
            Neqo ((1, nat_adt 4), (2, nat_adt 4));
            Neqo ((1, nat_adt 4), (3, nat_adt 4));
            Neqo ((2, nat_adt 4), (3, nat_adt 4));
          ];
    };
    {
      name = "sudoku_4x4";
      args =
        [
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
        ];
      body =
        conj
          [
            Rel
              ( "valid_4x4",
                [
                  (0, nat_adt 4); (1, nat_adt 4); (2, nat_adt 4); (3, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (0, nat_adt 4); (1, nat_adt 4); (4, nat_adt 4); (5, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (0, nat_adt 4); (4, nat_adt 4); (8, nat_adt 4); (12, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (8, nat_adt 4);
                  (9, nat_adt 4);
                  (12, nat_adt 4);
                  (13, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (8, nat_adt 4);
                  (9, nat_adt 4);
                  (10, nat_adt 4);
                  (11, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (10, nat_adt 4);
                  (11, nat_adt 4);
                  (14, nat_adt 4);
                  (15, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (12, nat_adt 4);
                  (13, nat_adt 4);
                  (14, nat_adt 4);
                  (15, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (1, nat_adt 4); (5, nat_adt 4); (9, nat_adt 4); (13, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (4, nat_adt 4); (5, nat_adt 4); (6, nat_adt 4); (7, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (2, nat_adt 4); (3, nat_adt 4); (6, nat_adt 4); (7, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (3, nat_adt 4);
                  (7, nat_adt 4);
                  (11, nat_adt 4);
                  (15, nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  (2, nat_adt 4);
                  (6, nat_adt 4);
                  (10, nat_adt 4);
                  (14, nat_adt 4);
                ] );
          ];
    };
    {
      name = "maino";
      args =
        [
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
          nat_adt 4;
        ];
      body =
        conj
          [
            var_has_val (0, nat_adt 4) (nat_adv 4 3);
            var_has_val (2, nat_adt 4) (nat_adv 4 0);
            var_has_val (13, nat_adt 4) (nat_adv 4 0);
            var_has_val (15, nat_adt 4) (nat_adv 4 2);
            Rel
              ( "sudoku_4x4",
                [
                  (0, nat_adt 4);
                  (1, nat_adt 4);
                  (2, nat_adt 4);
                  (3, nat_adt 4);
                  (4, nat_adt 4);
                  (5, nat_adt 4);
                  (6, nat_adt 4);
                  (7, nat_adt 4);
                  (8, nat_adt 4);
                  (9, nat_adt 4);
                  (10, nat_adt 4);
                  (11, nat_adt 4);
                  (12, nat_adt 4);
                  (13, nat_adt 4);
                  (14, nat_adt 4);
                  (15, nat_adt 4);
                ] );
          ];
    };
  ]

let ex_sudoku_4x4_res_partial =
  [
    nat_adv 3 4;
    nat_adv 2 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 2 4;
    nat_adv 3 4;
    nat_adv 2 4;
    nat_adv 3 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 3 4;
    nat_adv 2 4;
  ]
(* run tests *)

let test_example (eskpm : 'a sk_prgm -> ('a * adv list) list) (ex_name : string)
    (prgm : 'a sk_prgm) (res : adv list list) =
  print_endline ex_name;
  let prgm_res = List.map snd (eskpm prgm) in
  assert (List.sort compare prgm_res = List.sort compare res)

let test_example_partial (eskpm : 'a sk_prgm -> ('a * adv list) list)
    (ex_name : string) (prgm : 'a sk_prgm) (res : adv list) =
  print_endline ex_name;
  let prgm_res = List.map snd (eskpm prgm) in
  assert (List.mem res prgm_res)

let test_example_weight (eskpm : 'a sk_prgm -> ('a * adv list) list)
    (ex_name : string) (prgm : 'a sk_prgm) (res : ('a * adv list) list) =
  print_endline ex_name;
  let prgm_res = eskpm prgm in
  assert (List.sort compare prgm_res = List.sort compare res)
