module

import Mathlib.Data.Nat.Bits
import Aesop

public inductive Value.Tag where
  | undefined
  | unit
  | i32
  | f32
  | bool
deriving DecidableEq

public inductive Value : Value.Tag → Type
  | unitVal : Value .unit
  | boolVal (val : Bool) : Value .bool
  | i32Val (val : Int32) : Value .i32
  | f32Val (val : Float32) : Value .f32

public def Value.default : (tag : Tag) → tag ≠ .undefined → Value tag
  | .undefined, h => (h rfl).elim
  | .unit, _ => .unitVal
  | .i32, _ => .i32Val 0
  | .f32, _ => .f32Val 0
  | .bool, _ => .boolVal false

public instance : Nonempty (Value .bool) := ⟨.boolVal false⟩
