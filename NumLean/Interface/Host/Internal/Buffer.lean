/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array

/-!
# `ArrayType (Buffer K) K`

`Buffer K` is the packed storage for every `ByteRepr K`. Each method of the instance is a direct
reference to the `Buffer` function (`@[inline]` definitions, themselves inline-C memcpys for the
scalar types), so generic code against `ArrayType.uget`/`uset` specialised at `Buffer K` compiles
to the same loop as code written against `Buffer.uget`/`Buffer.uset`. The laws are the `Buffer`
lemmas of `Storage/BufferLemmas.lean`, `Storage/Buffer/OpsLemmas.lean` and
`Storage/Buffer/BuildLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- The construction of the instance `ArrayType (Buffer K) K` (declared in
`Interface/Host/Buffer.lean`). -/
@[inline, instance_reducible]
def Internal.instArrayTypeBuffer {K : Type} {n : Nat} [ByteRepr K n]
    [NeZero n] : ArrayType (Buffer K) K where
  toArray := Buffer.toArray
  ofArray := Buffer.ofArray
  toArray_ofArray := Buffer.Lemmas.toArray_ofArray
  ofArray_toArray := Buffer.Lemmas.ofArray_toArray
  size := Buffer.size
  size_eq xs := (Buffer.Lemmas.size_toArray xs).symm
  get := Buffer.get
  get_eq := Buffer.Lemmas.get_eq_getElem_toArray
  uget := Buffer.uget
  uget_eq := Buffer.Lemmas.uget_eq_get
  set := Buffer.set
  toArray_set := Buffer.Lemmas.toArray_set
  uset := Buffer.uset
  uset_eq := Buffer.Lemmas.uset_eq_set
  push := Buffer.push
  toArray_push := Buffer.Lemmas.toArray_push
  pop := Buffer.pop
  toArray_pop := Buffer.Lemmas.toArray_pop
  append := Buffer.append
  toArray_append := Buffer.Lemmas.toArray_append
  swap := Buffer.swap
  toArray_swap := Buffer.Lemmas.toArray_swap
  replicate := Buffer.replicate
  toArray_replicate := Buffer.Lemmas.toArray_replicate
  emptyWithCapacity := Buffer.emptyWithCapacity
  toArray_emptyWithCapacity := Buffer.Lemmas.toArray_emptyWithCapacity
  reserve := Buffer.reserve
  toArray_reserve := Buffer.Lemmas.toArray_reserve
  copyRange := Buffer.copyRange
  toArray_copyRange := Buffer.Lemmas.toArray_copyRange
  ofFn := Buffer.ofFn
  toArray_ofFn := Buffer.Lemmas.toArray_ofFn
  ofFnBlocks := Buffer.ofFnBlocks
  toArray_ofFnBlocks_size n w {_} f g := by simp [Buffer.Lemmas.toArray_ofFnBlocks]
  getElem_toArray_ofFnBlocks n w {_} f g i j := by
    simp only [Buffer.Lemmas.getElem_toArray, Buffer.Lemmas.get_ofFnBlocks]

attribute [local instance] Internal.instArrayTypeBuffer

end NumLean
