/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple
public import NumLean.Index.HTupleLemmas
public import NumLean.Index.HTuple.Notation
public import NumLean.Index.HTuple.RefinesLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas

@[expose] public section

namespace NumLean

open NumLean.HTuple.Profile.Lemmas
namespace Tests

namespace HTupleProfileRefines

open HTuple

example : (hp(•, •)).StrictlyRefines hp(•) :=
  inferInstance

example : (hp((•, •), •)).StrictlyRefines hp(•, •) :=
  inferInstance

example {p q : HTuple.Profile} [p.StrictlyRefines q] : p.Refines q :=
  inferInstance

example (p : HTuple.Profile) : p.StrictlyRefines p → False :=
  HTuple.Profile.Lemmas.not_strictlyRefines_self p

end HTupleProfileRefines

end Tests

end NumLean
