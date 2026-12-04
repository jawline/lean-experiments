module

import Mathlib.Data.Nat.Bits
import Aesop

public import StackMachine.Value

namespace Value

public inductive ArithmeticBinOp where
  | add
  | subtract
  | multiply
  | divide

@[expose] public def ArithmeticBinOp.is_legal_operation_for_type (_op : ArithmeticBinOp)
    (tag : Tag) : Bool :=
  match tag with
  | .unit | .i32 | .f32 => true
  | .undefined | .bool => false

public def ArithmeticBinOp.implementation (op : ArithmeticBinOp)
    : (tag : Tag) → op.is_legal_operation_for_type tag = true → Value tag → Value tag → Value tag
  | .unit, _, _, _ => .unitVal
  | .i32, _, .i32Val a, .i32Val b =>
      .i32Val
        (match op with
          | .add => a + b
          | .subtract => a - b
          | .multiply => a * b
          | .divide => a / b)
  | .f32, _, .f32Val a, .f32Val b =>
      .f32Val
        (match op with
          | .add => a + b
          | .subtract => a - b
          | .multiply => a * b
          | .divide => a / b)
  | .undefined, h, _, _ => nomatch h
  | .bool, h, _, _ => nomatch h

public def binOp {t : Tag} (op : ArithmeticBinOp)
    (select_implementation
      : (tag : Tag) → op.is_legal_operation_for_type tag = true → Value tag → Value tag → Value tag)
    (lhs : Value t) (rhs : Value t) (h : op.is_legal_operation_for_type t = true)
    : Value t :=
  select_implementation t h lhs rhs

public inductive ComparisonBinOp where
  | equal
  | not_equal
  | greater_than
  | less_than

@[expose] public def ComparisonBinOp.is_legal_operation_for_type (op : ComparisonBinOp) (tag : Tag) : Bool :=
  match tag with
  | .undefined | .unit => false
  | .bool =>
      match op with
      | .greater_than | .less_than => false
      | .equal | .not_equal => true
  | .i32 | .f32 => true

public def ComparisonBinOp.implementation (op : ComparisonBinOp)
    : (tag : Tag) → op.is_legal_operation_for_type tag = true → Value tag → Value tag → Value .bool
  | .undefined, h, _, _ => nomatch h
  | .unit, h, _, _ => nomatch h
  | .bool, h, .boolVal a, .boolVal b =>
      match op with
      | .equal => .boolVal (a == b)
      | .not_equal => .boolVal (a != b)
      | .greater_than => nomatch h
      | .less_than => nomatch h
  | .i32, _, .i32Val a, .i32Val b =>
      .boolVal
        (match op with
          | .equal => a == b
          | .not_equal => a != b
          | .greater_than => a > b
          | .less_than => a < b)
  | .f32, _, .f32Val a, .f32Val b =>
      .boolVal
        (match op with
          | .equal => a == b
          | .not_equal => a != b
          | .greater_than => a > b
          | .less_than => a < b)

public inductive BinOp where
  | arithmeticBinOp (op : ArithmeticBinOp)
  | comparisonBinOp (op : ComparisonBinOp)

@[expose] public def BinOp.resultTag : BinOp → Tag → Tag
  | .arithmeticBinOp _, tag => tag
  | .comparisonBinOp _, _ => .bool

@[expose] public def BinOp.is_legal_operation_for_type : BinOp → Tag → Bool
  | .arithmeticBinOp op, tag => op.is_legal_operation_for_type tag
  | .comparisonBinOp op, tag => op.is_legal_operation_for_type tag

public def BinOp.implementation
    : (op : BinOp) → (tag : Tag) → op.is_legal_operation_for_type tag = true
      → Value tag → Value tag → Value (op.resultTag tag)
  | .arithmeticBinOp aop, tag, h, lhs, rhs =>
      ArithmeticBinOp.implementation aop tag h lhs rhs
  | .comparisonBinOp cop, tag, h, lhs, rhs =>
      ComparisonBinOp.implementation cop tag h lhs rhs

-- Demonstrate that all binary operations never produce an undefined.
-- This is valid because Value.undefined cannot be used in any operation.
-- Binary operations are defined as op : {tag}  tag Value -> tag Value -> (BinOp.resultType op tag) Value
public theorem BinOp.allBinaryOperationsYieldWellDefinedValues {op : BinOp} {tag : Tag}
    (h : op.is_legal_operation_for_type tag = true) :
    op.resultTag tag ≠ .undefined := by
  cases op with
  | arithmeticBinOp aop =>
      cases tag with
      | undefined =>
          simp [BinOp.is_legal_operation_for_type,
            ArithmeticBinOp.is_legal_operation_for_type] at h
      | unit => simp [BinOp.resultTag]
      | i32 => simp [BinOp.resultTag]
      | f32 => simp [BinOp.resultTag]
      | bool =>
          simp [BinOp.is_legal_operation_for_type,
            ArithmeticBinOp.is_legal_operation_for_type] at h
  | comparisonBinOp cop => simp [BinOp.resultTag]

end Value
