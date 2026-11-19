module

public import HelloWorld.Value
public import HelloWorld.BinOp
public import HelloWorld.Environment
public import HelloWorld.RuntimeStack

open Value
open Environment
open CheckedLang

namespace CheckedExpr

mutual
  public inductive CheckedExpr (symbols : EnvironmentSymbols) :
      StackCtx → ValueTag → StackCtx → Type where
    | atom {ctx : StackCtx} {tag : ValueTag} (val : Value tag) :
        CheckedExpr symbols ctx tag ctx
    | binOp {ctx ctx1 ctx2 : StackCtx} {tag : ValueTag} (op : BinOp)
        (lhs : CheckedExpr symbols ctx tag ctx1)
        (rhs : CheckedExpr symbols ctx1 tag ctx2)
        (h : op.is_legal_operation_for_type tag = true) :
        CheckedExpr symbols ctx (op.resultTag tag) ctx2
    | allocate {ctx : StackCtx} (n : Nat) :
        CheckedExpr symbols ctx .unit (List.replicate n .undefined ++ ctx)
    | deallocate {ctx : StackCtx} (n : Nat) (h : n ≤ ctx.length) :
        CheckedExpr symbols ctx .unit (ctx.drop n)
    | get {ctx : StackCtx} {tag : ValueTag} (n : Nat)
        (h : ctx[n]? = some tag) (hne : tag ≠ .undefined) :
        CheckedExpr symbols ctx tag ctx
    | set {ctx ctx1 : StackCtx} {tag : ValueTag} (n : Nat)
        (e : CheckedExpr symbols ctx tag ctx1)
        (hn : n < ctx1.length) :
        CheckedExpr symbols ctx .unit (ctx1.set n tag)
    | branch {ctx ctx1 ctx2 : StackCtx} {tag : ValueTag}
        (cmp : CheckedExpr symbols ctx .bool ctx1)
        (lhs : CheckedExpr symbols ctx1 tag ctx2)
        (rhs : CheckedExpr symbols ctx1 tag ctx2) :
        CheckedExpr symbols ctx tag ctx2
    | call {ctx ctx' : StackCtx} (function : FunctionReference symbols)
        (arguments : CheckedArgs symbols ctx (symbols.get function.function_slot).2.inputs ctx')
        (hout : (symbols.get function.function_slot).2.output ≠ .undefined) :
        CheckedExpr symbols ctx (symbols.get function.function_slot).2.output ctx'

  public inductive CheckedArgs (symbols : EnvironmentSymbols) :
      StackCtx → List ValueTag → StackCtx → Type where
    | nil {ctx : StackCtx} : CheckedArgs symbols ctx [] ctx
    | cons {ctx ctx1 ctx2 : StackCtx} {tag : ValueTag} {tags : List ValueTag}
        (arg : CheckedExpr symbols ctx tag ctx1)
        (rest : CheckedArgs symbols ctx1 tags ctx2) :
        CheckedArgs symbols ctx (tag :: tags) ctx2
end

end CheckedExpr
