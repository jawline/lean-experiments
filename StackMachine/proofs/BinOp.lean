module

public import StackMachine.BinOp

namespace Value

public def ArithmeticBinOp.is_commutative (op : ArithmeticBinOp) (tag : Tag)
    : Prop :=
  ∀ (h : op.is_legal_operation_for_type tag = true) (a b : Value tag),
    ArithmeticBinOp.implementation op tag h a b
    = ArithmeticBinOp.implementation op tag h b a

public def ArithmeticBinOp.is_commutative_i32 : ArithmeticBinOp → Bool
  | .add | .multiply => true
  | .subtract | .divide => false

public theorem ArithmeticBinOp.is_commutative_i32_correct (op : ArithmeticBinOp)
    : match ArithmeticBinOp.is_commutative_i32 op with
      | true => ArithmeticBinOp.is_commutative op .i32
      | false => ¬ ArithmeticBinOp.is_commutative op .i32 := by
  cases op with
  | add =>
      intro h a b
      cases a <;> cases b
      simp [ArithmeticBinOp.implementation, ArithmeticBinOp.evalInt32, Int32.add_comm]
  | multiply =>
      intro h a b
      cases a <;> cases b
      simp [ArithmeticBinOp.implementation, ArithmeticBinOp.evalInt32, Int32.mul_comm]
  | subtract =>
      intro h
      have h' := h rfl (.i32Val 5) (.i32Val 3)
      simp [ArithmeticBinOp.implementation, ArithmeticBinOp.evalInt32] at h'
  | divide =>
      intro h
      have h' := h rfl (.i32Val 6) (.i32Val 3)
      simp [ArithmeticBinOp.implementation, ArithmeticBinOp.evalInt32] at h'

end Value