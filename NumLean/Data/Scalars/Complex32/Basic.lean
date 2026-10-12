module

public import Init.Data.Float

@[expose] public section

namespace NumLean

@[unbox]
structure Complex32 where
  (re im : Float32)

attribute [ext] Complex32

end NumLean
