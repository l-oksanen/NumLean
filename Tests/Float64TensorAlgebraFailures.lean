module

public import NumLean.Data.Scalars.Float64.TensorAlgebra

@[expose] public section

namespace NumLean.Tests.Float64TensorAlgebraFailures

set_option backward.do.legacy false

open Tensor VectorType

/--
error: Application type mismatch: The argument
  HTuple.prod j j
has type
  HTuple ℕ (HTuple.Profile.prod rc rc)
but is expected to have type
  HTuple ℕ (HTuple.Profile.prod ra rc)
in the application
  ↑amap (HTuple.prod j j)
-/
#guard_msgs in
def tensorGemvBadA {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod rows cols) h(an))
    (x : Float64Vector xn) (xmap : Layout cols h(xn))
    (y : Float64Vector yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Float64Vector yn :=
  let _ := fun (j : Shape rc) => amap (j.prod j)
  y

/--
error: Application type mismatch: The argument
  HTuple.prod j j
has type
  HTuple ℕ (HTuple.Profile.prod rc rc)
but is expected to have type
  HTuple ℕ (HTuple.Profile.prod rr rc)
in the application
  ↑amap (HTuple.prod j j)
-/
#guard_msgs in
def tensorGerBadA {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : Float)
    (x : Float64Vector xn) (xmap : Layout rows h(xn))
    (y : Float64Vector yn) (ymap : Layout cols h(yn))
    (A : Float64Vector an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Float64Vector an :=
  let _ := fun (j : Shape rc) => amap (j.prod j)
  A

/--
error: Application type mismatch: The argument
  HTuple.prod k k
has type
  HTuple ℕ (HTuple.Profile.prod rk rk)
but is expected to have type
  HTuple ℕ (HTuple.Profile.prod ri rk)
in the application
  ↑amap (HTuple.prod k k)
-/
#guard_msgs in
def tensorGemmBadA {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Float64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Float64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Float64Vector cn :=
  let _ := fun (k : Shape rk) => amap (k.prod k)
  C

/--
error: Application type mismatch: The argument
  HTuple.prod i j
has type
  HTuple ℕ (HTuple.Profile.prod ri rj)
but is expected to have type
  HTuple ℕ (HTuple.Profile.prod rk rj)
in the application
  ↑bmap (HTuple.prod i j)
-/
#guard_msgs in
def tensorGemmBadB {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Float64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Float64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Float64Vector cn :=
  let _ := fun (i : Shape ri) (j : Shape rj) => bmap (i.prod j)
  C

/--
error: Application type mismatch: The argument
  HTuple.prod j j
has type
  HTuple ℕ (HTuple.Profile.prod rj rj)
but is expected to have type
  HTuple ℕ (HTuple.Profile.prod ri rj)
in the application
  ↑cmap (HTuple.prod j j)
-/
#guard_msgs in
def tensorGemmBadC {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Float64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Float64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Float64Vector cn :=
  let _ := fun (j : Shape rj) => cmap (j.prod j)
  C

end NumLean.Tests.Float64TensorAlgebraFailures
