module

public import NumLean.Interfaces.ArrayType
public meta import NumLean.Interfaces.ArrayType

@[expose] public section

/-!
Checks of `ArrayType` (`NumLean/Interfaces/ArrayType.lean`): the generic lemmas apply at an
arbitrary storage, and the `Array K` instance computes.
-/

namespace NumLean.Tests.ArrayType

open NumLean ArrayType

section Generic

variable {Ks K : Type} [ArrayType Ks K]

example (xs : Ks) (i : Nat) (x : K) (h : i < size xs) (h' : i < size (set xs i x h)) :
    get (set xs i x h) i h' = x := by simp

example (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) :
    size (uset xs i x h) = size xs := by simp

example (xs : Ks) (x : K) : size (push xs x) = size xs + 1 := by simp

example (xs : Ks) (x : K) (h : size xs < size (push xs x)) : get (push xs x) (size xs) h = x := by
  simp

example (m : Nat) (x : K) (i : Nat) (h : i < size (replicate (Ks := Ks) m x)) :
    get (replicate (Ks := Ks) m x) i h = x := by simp

example (m : Nat) (f : Fin m → K) (i : Fin m) (h : i.val < size (ofFn (Ks := Ks) m f)) :
    get (ofFn (Ks := Ks) m f) i.val h = f i := by simp

example (n w : Nat) (f : Fin n → Nat) (g : Nat → Fin w → K) (i : Fin n) (j : Fin w)
    (h : i.val * w + j.val < size (ofFnBlocks (Ks := Ks) n w f g)) :
    get (ofFnBlocks (Ks := Ks) n w f g) (i.val * w + j.val) h = g (f i) j := get_ofFnBlocks ..

example (n w : Nat) (f : Fin n → Nat) (g : Nat → Fin w → K) :
    size (ofFnBlocks (Ks := Ks) n w f g) = n * w := by
  simp

example (xs : Ks) : ofArray (toArray xs) = xs := by simp

example (xs ys : Ks) (h : toArray xs = toArray ys) : xs = ys := ext_toArray h

example (xs ys : Ks) (hs : size xs = size ys)
    (h : ∀ i (hi : i < size xs), get xs i hi = get ys i (hs ▸ hi)) : xs = ys := ArrayType.ext hs h

example (xs ys : Ks) (i : Nat) (hi : i < size xs) (h : i < size (append xs ys)) :
    get (append xs ys) i h = get xs i hi := get_append_left xs ys hi h

example (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs)
    (hk : i < size (swap xs i j hi hj)) : get (swap xs i j hi hj) i hk = get xs j hj := by simp

end Generic

section Array

/-- Everything through the class, at the specification storage. -/
def sample : Array Nat :=
  let xs : Array Nat := ArrayType.ofFn 5 fun i => i.val * i.val
  let xs := ArrayType.push xs 100
  if h : 2 < ArrayType.size xs then ArrayType.set xs 2 7 h else xs

#guard sample == #[0, 1, 7, 9, 16, 100]
#guard (ArrayType.ofFnBlocks (Ks := Array Nat) 3 4 (fun i => 10 * i.val) fun a j => a + j.val)
  == #[0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23]
#guard ArrayType.toArray (ArrayType.pop sample) == #[0, 1, 7, 9, 16]
#guard ArrayType.toArray (ArrayType.append sample sample) == sample ++ sample
#guard ArrayType.size (ArrayType.emptyWithCapacity (Ks := Array Nat) 8) == 0
#guard ArrayType.toArray (ArrayType.replicate (Ks := Array Nat) 3 4) == #[4, 4, 4]
#guard (if h : (3 : USize).toNat < ArrayType.size sample then
          ArrayType.uget sample 3 h else 0) == 9
#guard (if h : (3 : USize).toNat < ArrayType.size sample then
          ArrayType.toArray (ArrayType.uset sample 3 0 h) else #[]) == #[0, 1, 7, 0, 16, 100]
#guard (if h : 1 < ArrayType.size sample then
          if h' : 4 < ArrayType.size sample then ArrayType.toArray (ArrayType.swap sample 1 4 h h')
          else #[] else #[]) == #[0, 16, 7, 9, 1, 100]

example : size (#[1, 2, 3] : Array Nat) = 3 := rfl
example (a : Array Nat) : toArray (ofArray (Ks := Array Nat) a) = a := toArray_ofArray a

end Array

end NumLean.Tests.ArrayType
