(* TensorSemiring with standard + and * *)
module Add_mul :
  Semiring_array.S with type elt = float with type arr = Nx.float64_t = struct
  type elt = float
  type arr = Nx.float64_t

  let zero = 0.0
  let one = 1.0
  let init = Nx.init Float64
  let get idx a = (Nx.get (Array.to_list idx) a |> Nx.to_array).(0)
  let shape = Nx.shape
  let reshape = Fun.flip Nx.reshape
  let concat_horizontal a b = Nx.concatenate ~axis:0 [ a; b ]
  let sum axis x = Nx.sum ~axes:[ axis ] ~keepdims:false x
  let add x y = Nx.add x y
  let mul x y = Nx.mul x y
  let smul s x = Nx.rmul_s s x
  let print x = Nx.print_data x
end

(* TensorSemiring with max and add (max tropical semiring) *)
module Max_add :
  Semiring_array.S with type elt = float with type arr = Nx.float64_t = struct
  type elt = float
  type arr = Nx.float64_t

  let zero = Float.neg_infinity
  let one = 0.0
  let init = Nx.init Float64
  let get idx a = (Nx.get (Array.to_list idx) a |> Nx.to_array).(0)
  let shape = Nx.shape
  let reshape = Fun.flip Nx.reshape
  let concat_horizontal a b = Nx.concatenate ~axis:0 [ a; b ]
  let sum axis x = Nx.max ~axes:[ axis ] ~keepdims:false x
  let add x y = Nx.maximum x y
  let mul x y = Nx.add x y
  let smul s x = Nx.radd_s s x
  let print x = Nx.print_data x
end

(* TensorSemiring with max and min (max min/fuzzy semiring) *)
module Max_min :
  Semiring_array.S with type elt = float with type arr = Nx.float64_t = struct
  type elt = float
  type arr = Nx.float64_t

  let zero = Float.neg_infinity
  let one = Float.infinity
  let init = Nx.init Float64
  let get idx a = (Nx.get (Array.to_list idx) a |> Nx.to_array).(0)
  let shape = Nx.shape
  let reshape = Fun.flip Nx.reshape
  let concat_horizontal a b = Nx.concatenate ~axis:0 [ a; b ]
  let sum axis x = Nx.max ~axes:[ axis ] ~keepdims:false x
  let add x y = Nx.maximum x y
  let mul x y = Nx.minimum x y
  let smul s x = Nx.rminimum_s s x
  let print x = Nx.print_data x
end
