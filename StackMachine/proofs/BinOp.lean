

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
      intro (h : ArithmeticBinOp.is_legal_operation_for_type .add .i32 = true)
        (a : Value .i32) (b : Value .i32)
      cases a with
      | i32Val x =>
          cases b with
          | i32Val y =>
              simp [ArithmeticBinOp.implementation, Int32.add_comm]
  | multiply =>
      intro (h : ArithmeticBinOp.is_legal_operation_for_type .multiply .i32 = true)
        (a : Value .i32) (b : Value .i32)
      cases a with
      | i32Val x =>
          cases b with
          | i32Val y =>
              simp [ArithmeticBinOp.implementation, Int32.mul_comm]
  | subtract =>
      intro (h : ArithmeticBinOp.is_commutative .subtract .i32)
      have h' := h rfl (.i32Val 5) (.i32Val 3)
      simp [ArithmeticBinOp.implementation] at h'
  | divide =>
      intro (h : ArithmeticBinOp.is_commutative .divide .i32)
      have h' := h rfl (.i32Val 6) (.i32Val 3)
      simp [ArithmeticBinOp.implementation] at h'

