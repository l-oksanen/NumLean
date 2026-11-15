module

public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Internal.Array

/-!
# `ArrayType (Buffer K) K`

`Buffer K` is the packed storage for every `ByteRepr K`. Each method of the instance is a direct
reference to the `Buffer` function (`@[inline]` definitions, themselves inline-C memcpys for the
scalar types), so generic code against `ArrayType.uget`/`uset` specialised at `Buffer K` compiles
to the same loop as code written against `Buffer.uget`/`Buffer.uset`. The laws are the `Buffer`
lemmas of `Storage/BufferLemmas.lean`, `Storage/BufferOpsLemmas.lean` and
`Storage/BufferBuildLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- Packed arrays are an `ArrayType` for every `ByteRepr K`; `replicate`, `ofFn` and `ofFnBlocks`
allocate without a fill. -/
@[inline] instance {K : Type} {n : Nat} [ByteRepr K n] [NeZero n] : ArrayType (Buffer K) K where
  toArray := Buffer.toArray
  ofArray := Buffer.ofArray
  toArray_ofArray := Buffer.toArray_ofArray
  ofArray_toArray := Buffer.ofArray_toArray
  size := Buffer.size
  size_eq xs := (Buffer.size_toArray xs).symm
  get := Buffer.get
  get_eq := Buffer.get_eq_getElem_toArray
  uget := Buffer.uget
  uget_eq := Buffer.uget_eq_get
  set := Buffer.set
  toArray_set := Buffer.toArray_set
  uset := Buffer.uset
  uset_eq := Buffer.uset_eq_set
  push := Buffer.push
  toArray_push := Buffer.toArray_push
  pop := Buffer.pop
  toArray_pop := Buffer.toArray_pop
  append := Buffer.append
  toArray_append := Buffer.toArray_append
  swap := Buffer.swap
  toArray_swap := Buffer.toArray_swap
  replicate := Buffer.replicate
  toArray_replicate := Buffer.toArray_replicate
  emptyWithCapacity := Buffer.emptyWithCapacity
  toArray_emptyWithCapacity := Buffer.toArray_emptyWithCapacity
  reserve := Buffer.reserve
  toArray_reserve := Buffer.toArray_reserve
  copyRange := Buffer.copyRange
  toArray_copyRange := Buffer.toArray_copyRange
  ofFn := Buffer.ofFn
  toArray_ofFn := Buffer.toArray_ofFn
  ofFnBlocks := Buffer.ofFnBlocks
  toArray_ofFnBlocks_size n w {_} f g := by simp [Buffer.toArray_ofFnBlocks]
  getElem_toArray_ofFnBlocks n w {_} f g i j := by
    simp only [Buffer.getElem_toArray, Buffer.get_ofFnBlocks]

end NumLean
