/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Constants
public import NumLean.Rounding.Internal.IEEE.ErrorFree
public import NumLean.Rounding.Internal.IEEE.Exact
public import NumLean.Rounding.Internal.IEEE.ExactOps
public import NumLean.Rounding.Internal.IEEE.Fma
public import NumLean.Rounding.Internal.IEEE.Grid
public import NumLean.Rounding.Internal.IEEE.Literals
public import NumLean.Rounding.Internal.IEEE.Model.Basic
public import NumLean.Rounding.Internal.IEEE.Model.Compare
public import NumLean.Rounding.Internal.IEEE.Model.Floor
public import NumLean.Rounding.Internal.IEEE.Model.Fma
public import NumLean.Rounding.Internal.IEEE.Model.Mantissa
public import NumLean.Rounding.Internal.IEEE.Model.OfScientific
public import NumLean.Rounding.Internal.IEEE.Model.Ops
public import NumLean.Rounding.Internal.IEEE.Model.Pack
public import NumLean.Rounding.Internal.IEEE.Model.Round
public import NumLean.Rounding.Internal.IEEE.Model.Sqrt
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Rounding.Internal.IEEE.OfIEEEBinary
public import NumLean.Rounding.Internal.IEEE.RoundingFamily
public import NumLean.Rounding.Internal.IEEE.StandardModel
public import NumLean.Rounding.Internal.IEEE.TwoPow
@[expose] public section

/-!
# The IEEE layer

The laws of the IEEE binary floats: the correctness proofs of core's `Float.Model` (`Model/`) and the layer
`IEEEBinary` with its consequences (`Binary.lean` and its neighbours), which serve
`NumLean/Rounding/Instances.lean` and `NumLean/Rounding/ErrorFree.lean`. This file imports all of them.
-/
