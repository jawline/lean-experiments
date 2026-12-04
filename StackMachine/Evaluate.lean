module

public import StackMachine.Value
public import StackMachine.Environment
public import StackMachine.StackContext
public import StackMachine.RuntimeStack
public import StackMachine.CheckedExpr
public import StackMachine.EnvironmentWithImplementation
public import StackMachine.Typecheck

open Value
open BaseLang
open Environment
open CheckedExpr
open CheckedLang
open RuntimeStack
open Typecheck
open Implementation

namespace Evaluate

mutual
  public partial def evalChecked {symbols : EnvironmentSymbols}
      (env : EnvironmentWithImplementation symbols)
      {ctx : StackContext} {tag : Tag} {ctx' : StackContext}
      [Nonempty (Value tag)] :
      CheckedExpr symbols ctx tag ctx' → RuntimeStack ctx → Value tag × RuntimeStack ctx'
    | .atom val, stack => (val, stack)
    | .binOp (tag := operandTag) op lhs rhs is_legal, stack =>
        haveI : Nonempty (Value operandTag) := CheckedExpr.evaluationNeverProducesUndefinedValues lhs
        let (lv, stack1) := evalChecked env lhs stack
        let (rv, stack2) := evalChecked env rhs stack1
        (BinOp.implementation op operandTag is_legal lv rv, stack2)
    | .allocate n, stack => (.unitVal, RuntimeStack.allocate stack n)
    | .deallocate n h, stack => (.unitVal, RuntimeStack.deallocate stack n h)
    | .get (tag := tag) n h hne, stack =>
        (RuntimeStack.get stack n tag h hne, stack)
    | .set (tag := tag) n e hn, stack =>
        haveI : Nonempty (Value tag) := CheckedExpr.evaluationNeverProducesUndefinedValues e
        let (v, stack1) := evalChecked env e stack
        (.unitVal, RuntimeStack.set stack1 n tag v hn)
    | .branch (tag := tag) cmp lhs rhs, stack =>
        haveI : Nonempty (Value tag) := CheckedExpr.evaluationNeverProducesUndefinedValues lhs
        haveI : Nonempty (Value .bool) := ⟨.boolVal false⟩
        let (cond, stack1) := evalChecked env cmp stack
        match cond with
        | .boolVal b => if b then evalChecked env lhs stack1 else evalChecked env rhs stack1
    | .call ref args hout, stack =>
        let (calleeStack, stack1) := evalArgs env args stack
        let checkedFunction := EnvironmentWithImplementation.get env ref.function_slot
        haveI : Nonempty (Value (symbols.get ref.function_slot).2.output) :=
          ⟨Value.default _ hout⟩
        let (result, _) := evalChecked env checkedFunction.body calleeStack
        (result, stack1)

  -- Evaluate a CheckedArgs list, yielding a new stack of exactly the shape
  -- tags and a new local stack context (ctx') 
  public partial def evalArgs {symbols : EnvironmentSymbols}
      (env : EnvironmentWithImplementation symbols)
      {ctx : StackContext} {tags : List Tag} {ctx' : StackContext} :
      CheckedArgs symbols ctx tags ctx' → RuntimeStack ctx →
        RuntimeStack tags × RuntimeStack ctx'
    | .nil, stack => (.nil, stack)
    | .cons (tag := tag) arg rest, stack =>
        haveI : Nonempty (Value tag) := CheckedExpr.evaluationNeverProducesUndefinedValues arg
        let (v, stack1) := evalChecked env arg stack
        let (calleeRest, stack2) := evalArgs env rest stack1
        (.value v calleeRest, stack2)
end

public def eval {symbols : EnvironmentSymbols} (env : EnvironmentWithImplementation symbols)
    {tag : Tag} {ctx' : StackContext} (expr : CheckedExpr symbols [] tag ctx') :
    Value tag :=
  haveI : Nonempty (Value tag) := CheckedExpr.evaluationNeverProducesUndefinedValues expr
  (evalChecked env expr .nil).1

public def evalTyped {symbols : EnvironmentSymbols} (env : EnvironmentWithImplementation symbols)
    {ctx : StackContext} (k : TypedExpr symbols ctx) (stack : RuntimeStack ctx) :
    Value k.tag × RuntimeStack k.outputContext :=
  haveI : Nonempty (Value k.tag) := CheckedExpr.evaluationNeverProducesUndefinedValues k.expr
  evalChecked env k.expr stack

end Evaluate
