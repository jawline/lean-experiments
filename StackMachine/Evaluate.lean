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

-- Any checked expression has a well-defined output tag, so `Value tag` is
-- always inhabited for expressions we might evaluate.
private theorem nonempty {symbols : EnvironmentSymbols} {ctx tag ctx' : _}
    (e : CheckedExpr symbols ctx tag ctx') : Nonempty (Value tag) :=
  CheckedExpr.evaluationNeverProducesUndefinedValues e

-- The `call` case can't use `nonempty` (it must inhabit the callee's declared
-- output type from the constructor's `hout` proof instead), so it gets its own
-- helper mirroring the one above.
private theorem nonemptyOutput {symbols : EnvironmentSymbols} {slot : Fin symbols.size}
    (hout : (symbols.get slot).2.output ≠ .undefined) :
    Nonempty (Value (symbols.get slot).2.output) := ⟨Value.default _ hout⟩

mutual
  public partial def evalChecked {symbols : EnvironmentSymbols}
      (env : EnvironmentWithImplementation symbols)
      {ctx : StackContext} {tag : Tag} {ctx' : StackContext}
      [Nonempty (Value tag)] :
      CheckedExpr symbols ctx tag ctx' → RuntimeStack ctx → Value tag × RuntimeStack ctx'
    | .atom val, stack => (val, stack)
    | .binOp (tag := operandTag) op lhs rhs is_legal, stack =>
        haveI := nonempty lhs
        let (lv, stack) := evalChecked env lhs stack
        let (rv, stack) := evalChecked env rhs stack
        (BinOp.implementation op operandTag is_legal lv rv, stack)
    | .allocate n, stack => (.unitVal, RuntimeStack.allocate stack n)
    | .deallocate n h, stack => (.unitVal, RuntimeStack.deallocate stack n h)
    | .get (tag := tag) n h hne, stack =>
        (RuntimeStack.get stack n tag h hne, stack)
    | .set (tag := tag) n e hn, stack =>
        haveI := nonempty e
        let (v, stack) := evalChecked env e stack
        (.unitVal, RuntimeStack.set stack n tag v hn)
    | .branch (tag := tag) cmp lhs rhs, stack =>
        haveI := nonempty lhs
        let (cond, stack) := evalChecked env cmp stack
        match cond with
        | .boolVal b => if b then evalChecked env lhs stack else evalChecked env rhs stack
    | .call ref args hout, stack =>
        let (calleeStack, stack) := evalArgs env args stack
        let checkedFunction := EnvironmentWithImplementation.get env ref.function_slot
        haveI := nonemptyOutput hout
        -- The callee's own output stack is discarded; `call` only propagates
        -- the result value, leaving the caller's stack (`stack`) unchanged.
        let (result, _) := evalChecked env checkedFunction.body calleeStack
        (result, stack)

  -- Evaluate a CheckedArgs list, yielding a new stack of exactly the shape
  -- tags and a new local stack context (ctx') 
  public partial def evalArgs {symbols : EnvironmentSymbols}
      (env : EnvironmentWithImplementation symbols)
      {ctx : StackContext} {tags : List Tag} {ctx' : StackContext} :
      CheckedArgs symbols ctx tags ctx' → RuntimeStack ctx →
        RuntimeStack tags × RuntimeStack ctx'
    | .nil, stack => (.nil, stack)
    | .cons (tag := tag) arg rest, stack =>
        haveI := nonempty arg
        let (v, stack) := evalChecked env arg stack
        let (calleeRest, stack) := evalArgs env rest stack
        (.value v calleeRest, stack)
end

public def eval {symbols : EnvironmentSymbols} (env : EnvironmentWithImplementation symbols)
    {tag : Tag} {ctx' : StackContext} (expr : CheckedExpr symbols [] tag ctx') :
    Value tag :=
  haveI := nonempty expr
  (evalChecked env expr .nil).1

public def evalTyped {symbols : EnvironmentSymbols} (env : EnvironmentWithImplementation symbols)
    {ctx : StackContext} (k : TypedExpr symbols ctx) (stack : RuntimeStack ctx) :
    Value k.tag × RuntimeStack k.outputContext :=
  haveI := nonempty k.expr
  evalChecked env k.expr stack

end Evaluate
