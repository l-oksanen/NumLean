/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Notation.Meta
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Tensor.Internal.Notation.Slice

/-!
# Notation for tensors

This file declares nothing; importing it brings the notation of `Tensor`. The syntax, its
elaborators, unexpanders and delaborators are in `Tensor/Internal/Notation/`. The examples are
checked in `Tests/Tensor/TensorNotation.lean` and `Tests/Tensor/TensorSliceFallback.lean`.

## The tensor type `X^[I]`

`X^[I]` is `Tensor X I` (`Internal/Notation/Elab.lean`, category `tensor_type_stx`, term elaborator
`tensor_index%[…]`). A numeral `n` in the index list stands for `Fin n`, a type stands for itself,
commas build right-associated products, and `[…]` groups:
* `Float^[4]` is `Tensor Float (Fin 4)`;
* `X^[I, J, K]` is `Tensor X (I × J × K)`, and `Float^[m, n, K]` is `Tensor Float (Fin m × Fin n × K)`;
* `X^[[I, J], K]` is `Tensor X ((I × J) × K)`, and `X^[[I, J], [K, L]]` is
  `Tensor X ((I × J) × (K × L))`;
* a tensor of tensors is `(Float^[2])^[2]`, printed `Float^[2]^[2]`.

`Tensor X I` is printed as `X^[I]` (the `app_unexpander` of `Tensor`).

## Tensors from a function: `⊞ i => …`

`⊞ i => body` is `Tensor.ofFn fun i => body`, with the index and scalar type read from the expected
type or from the binder (`Internal/Notation/Elab.lean`, term parser `⊞` followed by binders):
* `⊞ (i j : Fin 5) => if i = j then 1.0 else 0.0` is a `Float^[5, 5]`: with several binders the function is curried and the tensor is over the product of
  the binder types;
* the tuple form `⊞ ((i, j) : Fin 5 × Fin 5) => …` gives the same tensor, and `⊞ i => ⊞ j => …` a
  tensor of tensors, `Float^[5]^[5]`;
* if neither reading of several binders elaborates, the errors of the curried one are reported.

The `Tensor.ofFn` of a (curried) lambda is printed as `⊞ i j => body` (the unexpander of
`Tensor.ofFn`).

## Tensor literals: `⊞[…]`

`⊞[a, b, c]` is a vector and `⊞[[a, b, c], [d, e, f]]` a `2 × 3` tensor, nested to any rank. The
shape is read from the brackets (a literal of shape `[2, 3]` has type `Float^[2, 3]`), every row must
have the same shape, and the scalar type comes from the expected type or from the first entry:
* `⊞[1.0, 2, 3, 4] : Float^[4]`, `⊞[[1, 2, 3], [4, 5, 6]] : Float^[2, 3]`;
* `⊞[⊞[1.0, 2], ⊞[3.0, 4]] : Float^[2]^[2]`: a literal inside a literal is a tensor of tensors;
* errors: `ill-shaped Tensor literal: expected sub-shape [3], got [1]` and
  `Tensor literal shape mismatch: expected [2, 3], got [2, 2]`.

`Tensor.ofVector` at an index type of known shape is printed as `⊞[…]` (the delaborator).

## Slices: `x[a:b, i]&`

`A[axes]&` is an `InjectiveView` of the tensor `A` (`Internal/Notation/Slice.lean`, categories
`tensor_slice_axis` and `hrange_axis`; the trailing `&` distinguishes it from the entry `A[i, j]`).
The shape of the index type of `A` is read at elaboration time (`Unit`, `Fin n` and products
only), and each axis is one of
* `i`: a fixed coordinate, which drops the axis (`A[2, :]&` is row 2);
* `:`: the whole axis;
* `lo:hi`, `lo:` and `:hi`: a range, with `-k` counting from the end (`:-5`);
* `[a₁, a₂]`: the axes of a nested index `(I₁ × I₂)`, one entry for each side.

For example, for `A : X^[10, 8]` the term `A[2:5, 3]&` is an
`InjectiveView X (Fin (5 - 2)) (Fin 10 × Fin 8)`, and for `A : X^[[2, 2], [2, 2]]` the term
`A[[:, 0], [1, :]]&` is an `InjectiveView X (Fin 2 × Fin 2) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))`. A
slice of an index type whose shape is not recovered (`FinHTuple`, for instance) reports the missing
`TensorIndexType` instance; `Tests/Tensor/TensorSliceFallback.lean` pins the error texts. The result is
`Tensor.mkView` at a layout followed by `View.toInjective`, so `(A[2, :]&).set u.asView` writes a row
and `(A[2:5, :]&).data` recovers the tensor (`Tensor/View.lean`).

## Printing

Besides the unexpanders above, `toString` of a tensor (the instance in `Tensor/BasicLemmas.lean`)
prints its entries with `FinHTuple.printTensor`.
-/
