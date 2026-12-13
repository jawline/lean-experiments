module

public import StackMachine.Value
public import StackMachine.BinOp
public import StackMachine.Environment
public import StackMachine.StackContext
public import StackMachine.RuntimeStack

open Value
open Environment
open CheckedLang


mutual
  public inductive CheckedExpr (symbols : EnvironmentSymbols) :
      StackContext → Tag → StackContext → Type where
    | atom {ctx : StackContext} {tag : Tag} (val : Value tag) :
        CheckedExpr symbols ctx tag ctx
    | binOp {ctx ctx1 ctx2 : StackContext} {tag : Tag} (op : BinOp)
        (lhs : CheckedExpr symbols ctx tag ctx1)
        (rhs : CheckedExpr symbols ctx1 tag ctx2)
        (h : op.is_legal_operation_for_type tag = true) :
        CheckedExpr symbols ctx (op.resultTag tag) ctx2
    | allocate {ctx : StackContext} (n : Nat) :
        CheckedExpr symbols ctx .unit (List.replicate n .undefined ++ ctx)
    | deallocate {ctx : StackContext} (n : Nat) (h : n ≤ ctx.length) :
        CheckedExpr symbols ctx .unit (ctx.drop n)
    | get {ctx : StackContext} {tag : Tag} (n : Nat)
        (h : ctx[n]? = some tag) (hne : tag ≠ .undefined) :
        CheckedExpr symbols ctx tag ctx
    | set {ctx ctx1 : StackContext} {tag : Tag} (n : Nat)
        (e : CheckedExpr symbols ctx tag ctx1)
        (hn : n < ctx1.length) :
        CheckedExpr symbols ctx .unit (ctx1.set n tag)
    | branch {ctx ctx1 ctx2 : StackContext} {tag : Tag}
        (cmp : CheckedExpr symbols ctx .bool ctx1)
        (lhs : CheckedExpr symbols ctx1 tag ctx2)
        (rhs : CheckedExpr symbols ctx1 tag ctx2) :
        CheckedExpr symbols ctx tag ctx2
    | call {ctx ctx' : StackContext} (function : FunctionReference symbols)
        (arguments : CheckedArgs symbols ctx (symbols.get function.function_slot).2.inputs ctx')
        (hout : (symbols.get function.function_slot).2.output ≠ .undefined) :
        CheckedExpr symbols ctx (symbols.get function.function_slot).2.output ctx'

  -- A list of typechecked expressions which match the supplied tag list
  -- exactly. This demonstrates that when you populate a stack with the
  -- evaluation of these expressions you will get a stack context containing
  -- List Tag values.
  public inductive CheckedArgs (symbols : EnvironmentSymbols) :
      StackContext → List Tag → StackContext → Type where
    | nil {ctx : StackContext} : CheckedArgs symbols ctx [] ctx
    | cons {ctx ctx1 ctx2 : StackContext} {tag : Tag} {tags : List Tag}
        (arg : CheckedExpr symbols ctx tag ctx1)
        (rest : CheckedArgs symbols ctx1 tags ctx2) :
        CheckedArgs symbols ctx (tag :: tags) ctx2
end

-- This shows that for any CheckedExpr symbols ctx tag ctx' it is possible to
-- construct a value of type `Value tag`. In particular the tag is not
-- `.undefined`, the one tag for which no value can be constructed.
public theorem CheckedExpr.evaluationNeverProducesUndefinedValues {symbols : EnvironmentSymbols}
    {ctx : StackContext} {tag : Tag} {ctx' : StackContext} :
    CheckedExpr symbols ctx tag ctx' → Nonempty (Value tag)
  | .atom val => ⟨val⟩
  | .binOp op _ _ h => ⟨Value.default _ (BinOp.allBinaryOperationsYieldWellDefinedValues h)⟩
  | .allocate _ => ⟨.unitVal⟩
  | .deallocate _ _ => ⟨.unitVal⟩
  | .get _ _ hne => ⟨Value.default _ hne⟩
  | .set _ _ _ => ⟨.unitVal⟩
  | .branch _ lhs _ => CheckedExpr.evaluationNeverProducesUndefinedValues lhs
  | .call _ _ hout => ⟨Value.default _ hout⟩

