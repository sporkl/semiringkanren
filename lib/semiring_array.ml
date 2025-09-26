(* ndarray whose elements form a semiring *)
module type S = sig
  type elt
  type arr

  val zero : elt
  val one : elt

  val init :
    int array ->
    (int array -> elt) ->
    arr (* should return [|0|] in shape [||] case *)

  val get : int array -> arr -> elt
  val shape : arr -> int array
  val reshape : arr -> int array -> arr
  val concat_horizontal : arr -> arr -> arr

  (* axis, array. should reduce rank by one *)
  val sum : int -> arr -> arr
  val add : arr -> arr -> arr
  val mul : arr -> arr -> arr
  val smul : elt -> arr -> arr
  val print : arr -> unit
end
