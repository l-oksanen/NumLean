# Namind convention


  - `XOps A` means that type `A` provides same operations as `X`
  - `XArrayOps As` means that `As` provides array bulk `X` operations
  - `XTensorOps As` means that `As` provides tensor bulk `X` operations
    - if there operations are purely algorithimical, like copying data around then they are usually required to be lawful
    - if the operations are mathematical like addition then then are not required to be lawful and a separate class is usually created
  - `LawfulXOps A` means that `X` like-operations on `A` behaves as expected

## Storage

Numerical arrays are packed bytes with a logical array view. The design and its measurements are in
`ai/notes/storage_plan.md` (rules 1–11); this is the summary, bottom-up.

### Layers

  - **`ByteRepr X n`** (`NumLean/Interfaces/ByteRepr.lean`): a static encoding of `X` in `n` bytes
    with an alignment `align`. `read`/`write` take a `Nat` byte offset, `uread`/`uwrite` a `USize`
    byte offset (the fast paths; `uread_eq`/`uwrite_eq` tie them to the `Nat` versions). The laws
    are `read_write` (read-after-write), `getElem?_write_of_disjoint` (frame), `size_write` and
    `read_congr_offset` (the encoding does not depend on the offset), and only in the
    read-after-write direction: there is no `write (read bs) = bs`, because padding bytes and `NaN`
    payloads are not preserved. Instances: `UInt8/16/32/64`, `Int8/16/32/64`, `Float`, `Float32`
    (`NumLean/Data/ByteRepr/Scalars.lean`), `Complex64`, `Complex32`, `Uninitialized k` (`k` padding
    bytes, reads `()`), and products with C layout and explicit padding: each field sits at a
    multiple of its alignment and the size is padded to the largest alignment (`Float × Int8` is 16
    bytes, `Float32 × Int8` is 8; `Tests/ByteRepr.lean`).
  - **`Buffer K`** (`NumLean/Data/Buffer/`): the quotient of `ByteArray` by `Buffer.Rel K` (same
    element count, same decoded element at every index). Padding bytes, trailing bytes and `NaN`
    payloads are invisible, so `Buffer.ext` and `Buffer.ofArray_toArray` hold for every `K`,
    `Float` included. Quotients are erased, so at run time a `Buffer K` is a `ByteArray`. The spec
    views are `Buffer.toArray`/`Buffer.ofArray`; `Buffer.ofByteArray` is the constructor from raw
    bytes. `InPlace.lean` has `Buffer.uninit`, `ofFn`, `mapInPlace`, `zipWithInPlace`,
    `ofFnBlocks` and friends: construct into uninitialised memory, never fill and then overwrite.
  - **`ArrayType Ks K`** (`NumLean/Interfaces/ArrayType.lean`): unsized array storage with its laws
    in the class (storage laws are about moving bits, so there is no `Ops`/`Lawful` split). All laws
    are stated against `toArray`. Indices carry bound proofs: `get`/`set` take a `Nat`, `uget`/`uset`
    a `USize` (`uget_eq : uget xs i h = get xs i.toNat h`). Sizes are `Prop`s, never type indices.
    Instances: `Buffer K` for every `ByteRepr K n` with `NeZero n`
    (`NumLean/Data/Buffer/ArrayType.lean`) and `Array K`, the specification storage that `ℝ` and `ℂ`
    use.
  - **`HasFlatRepr X Ks nX`** (`NumLean/Interfaces/HasFlatRepr/`): `X` is `nX` scalars of the
    storage, with `nX` static.
  - **`Tensor X I`** (`NumLean/Data/Tensor/Basic.lean`): `data : Ks` and `size_data : ArrayType.size
    data = nI * nX`; `K^[n]` is `Tensor K (Fin n)`. Sizes are in types only here. `Tensor.uget` and
    `Tensor.uset` are flat `USize` access to the storage.
  - **Algebra** (`TensorType`, `TensorRingOps`, `TensorScatterAddOps`, `RealModelOps`) is stated on
    `Tensor`. Every `ArrayType` gets generic low-priority instances
    (`NumLean/Data/ArrayType/`), and `Complex64` additionally has native kernels
    (`NumLean/Data/Scalars/Complex64/`). Exact lawful instances exist only at `Array` storage
    (`instLawfulTensorRingOpsArray`); the float storages have rounding-error laws
    (`LawfulRoundingTensorRingOps`/`LawfulRoundingComplexTensorRingOps`: a-priori bounds valid for
    every summation order and only when compiled with `-ffp-contract=off`) and still no exact
    lawful instance.

### Run-time fast paths

  - Element access of the scalar types is `@[extern c inline]` (`memcpy` at a computed offset, no
    call, no boxing) in `NumLean/Data/ByteRepr/Native.lean`. Writes copy a shared array and mutate
    an exclusive one. The module imports only `Init` and is a `precompileModules` `lean_lib`, so
    `#eval` uses the `___boxed` wrappers. Composite types (products, `Complex*`) read through their
    components' fast paths.
  - `USize` offset arithmetic lives only in `unsafe` `implemented_by` bodies, with `lcProof` for the
    bounds (arrays are smaller than `USize.size` at run time); the logic uses `Nat` offsets.
  - Instances on the access path are `@[inline]`, and layout arithmetic is foldable (the
    `roundUpImpl` `csimp` removes `%` at run time).
  - To check a new fast path, compile a scratch file with `lake env lean -c` and read the C: the
    element loop must have no `lean_nat_*`, boxing, `lean_apply_*` or allocation per element.

### Alignment policy

The data of a `ByteArray` is at offset 24 of an 8-byte-aligned object, so it is 8-byte aligned and
never more. Kernels must not assume more: they peel to alignment or use unaligned loads. There are
no shifted layouts and no external objects. Absolute 16/32/64-byte alignment would need a core
change (aligned scalar-array allocation).

### No transitional code

There is no `FloatArray`-based storage, no sized view of `ArrayType`, and no compatibility alias.
`FloatArray` appears only as the baseline of the benchmarks.

### Float bits and postulates

`Float.ofBits_toBits` and `Float32.ofBits_toBits` are proved from the core `Float.Model`/
`Float32.Model`. The library depends only on `propext`, `Classical.choice` and `Quot.sound`;
`Tests/Audit.lean` checks this for every safe `NumLean.*` constant at build time.

### `unsafe` views and trusted run-time code

Every `unsafe` declaration has a docstring with the logical definition it implements and the
assumption that makes it sound. The ones that reinterpret or trust:

  - `Buffer.unsafeToByteArray` (`NumLean/Data/Buffer/Basic.lean`): the bytes of a buffer without a
    copy. The run time keeps `NaN` payloads and the logic does not, so only code that computes on
    the decoded values may use it (the C kernels).
  - `ArrayType.tensorOfData` (`NumLean/Data/ArrayType/Impl/TensorType.lean`) and
    `Tensor.ofBytesUnchecked`, `Tensor.elemCount`
    (`NumLean/Data/Scalars/Complex64/RealAction.lean`): build a `Tensor` with `size_data := lcProof`;
    the loop or kernel behind it keeps the size.
  - `Bytes.allocUninit`, `Bytes.unshareUninit` (uninitialised bytes; the caller writes every byte
    before reading), `Bytes.unboxIndex` and `Bytes.ltSizeDiv` (index unboxing after a size check),
    all in `NumLean/Data/ByteRepr/Native.lean`.
  - The `lcProof` bodies (`grep -rl lcProof NumLean`): `USize` offsets and indices, and sizes, are
    taken as in bounds. In `NumLean/Interfaces/ByteRepr.lean` (`ureadElemImpl`/`uwriteElemImpl`, the
    product `Impl`s), `NumLean/Data/ByteRepr/Scalars.lean`, `NumLean/Data/Buffer/Basic.lean`,
    `NumLean/Data/Buffer/InPlace.lean`, `NumLean/Data/ArrayType/Impl/TensorType.lean`,
    `NumLean/Data/ArrayType/Impl/TensorAlgebra.lean`, `NumLean/Data/ArrayType/TensorScatter.lean`,
    `NumLean/Data/Tensor/HasFlatRepr.lean`, `NumLean/Data/Scalars/Complex64/RealAction.lean`,
    `NumLean/Data/Scalars/Complex64/Impl/TensorAlgebra.lean` and
    `NumLean/Data/Scalars/Complex32/RealAction.lean`.
  - `Float.exactFloor`/`exactCeil`/`exactRound` (`NumLean/Data/Scalars/Float64/Floor.lean`) and the
    `Float32` versions (`Float32/Floor.lean`): the logical body is the exact model function
    (`Float.Model.UnpackedFloat.floorToIntegral` & co.), the compiled code is C
    `floor`/`ceil`/`round` (`floorf`/`ceilf`/`roundf`) through `implemented_by`. IEEE rounding to an
    integer is exact, so the two agree bit for bit, signed zeros included (`ceil (-0.3) = -0`);
    only the `NaN` payload differs, and the model identifies it. `Tests/ExactFloor.lean` pins the
    logical bodies to the C bits in the kernel and compares the compiled path and the model
    at run time. A proved replacement (bit manipulation on `toBits` with `@[csimp]`) was measured
    and rejected by rule 7 for both formats: it is 1.05–1.9× slower than the C call (plan note, Phase 3
    benchmark).
  - An unsafe gather that relies on a layout being in bounds, without `lcProof`:
    `Tensor.View.extractImpl` (`NumLean/Data/Tensor/View.lean`) calls `ArrayType.layoutGatherImpl`
    with the extraction map of the view.
