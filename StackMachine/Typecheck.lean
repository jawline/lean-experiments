module

public import StackMachine.Value
public import StackMachine.BinOp
public import StackMachine.Environment
public import StackMachine.BaseLang
public import StackMachine.StackContext
public import StackMachine.CheckedExpr
public import StackMachine.CheckedFunction

open Value
open BaseLang
open Environment
open CheckedExpr
open CheckedLang
open CheckedFunction

namespace Typecheck

public structure TypedExpr (symbols : EnvironmentSymbols) (ctx : StackContext) where
  tag : Tag
  outputContext : StackContext
  expr : CheckedExpr symbols ctx tag outputContext

public def ensure (p : Prop) [Decidable p] (err : String) : Except String (PLift p) :=
  if h : p then Except.ok ⟨h⟩ else Except.error err

-- Transport a checked expression across an equality of its output tag. The
-- explicit return type replaces the hand-written type annotations that bare
-- `▸` forced on every call site.
private def recast {symbols : EnvironmentSymbols} {ctx tag tag' ctx' : _}
    (h : tag = tag') (e : CheckedExpr symbols ctx tag ctx') :
    CheckedExpr symbols ctx tag' ctx' := h ▸ e

-- Same transport across an equality of the output context.
private def recastCtx {symbols : EnvironmentSymbols} {ctx tag ctx' ctx'' : _}
    (h : ctx' = ctx'') (e : CheckedExpr symbols ctx tag ctx') :
    CheckedExpr symbols ctx tag ctx'' := h ▸ e

public def ensureBinOp (op : BinOp) (lhs rhs : Tag)
    : Except String (PLift (lhs = rhs ∧ op.is_legal_operation_for_type lhs = true)) := do
  let ⟨h⟩ ← ensure (lhs = rhs) "Binary operation is illegal on values of different types"
  let ⟨q⟩ ← ensure (op.is_legal_operation_for_type lhs = true) "Binary operation is illegal on this type"
  return ⟨⟨h, q⟩⟩

public def constructBinOp (symbols : EnvironmentSymbols) (op : BinOp) {ctx : StackContext}
    (lhs : TypedExpr symbols ctx) (rhs : TypedExpr symbols lhs.outputContext)
    : Except String (TypedExpr symbols ctx) := do
  let ⟨h, q⟩ ← ensureBinOp op lhs.tag rhs.tag
  let rhsExpr := recast h.symm rhs.expr
  return ⟨op.resultTag lhs.tag, rhs.outputContext, .binOp op lhs.expr rhsExpr q⟩

public def typecheckWith (symbols : EnvironmentSymbols) (ctx : StackContext) :
    Expr → Except String (TypedExpr symbols ctx)
  | .atom (tag := tag) val => Except.ok ⟨tag, ctx, .atom val⟩
  | .allocate n =>
      Except.ok ⟨.unit, List.replicate n .undefined ++ ctx, .allocate n⟩
  | .deallocate n => do
      let ⟨h⟩ ← ensure (n ≤ ctx.length) "Deallocate exceeds the current frame size"
      return ⟨.unit, ctx.drop n, .deallocate n h⟩
  | .get n => do
      match h : ctx[n]? with
      | none => Except.error "Get index is out of bounds"
      | some tag => do
          let ⟨hne⟩ ← ensure (tag ≠ .undefined) "Get on an undefined cell"
          return ⟨tag, ctx, .get n h hne⟩
  | .set n e => do
      let eT ← typecheckWith symbols ctx e
      let ⟨hn⟩ ← ensure (n < eT.outputContext.length) "Set index is out of bounds"
      return ⟨.unit, eT.outputContext.set n eT.tag, .set n eT.expr hn⟩
  | .binOp op lhs rhs => do
      let lhsT ← typecheckWith symbols ctx lhs
      let rhsT ← typecheckWith symbols lhsT.outputContext rhs
      constructBinOp symbols op lhsT rhsT
  | .branch cmp lhs rhs => do
      let cmpT ← typecheckWith symbols ctx cmp
      let ⟨hbool⟩ ← ensure (cmpT.tag = .bool) "Branch condition must be a bool"
      let cmpExpr := recast hbool cmpT.expr
      let lhsT ← typecheckWith symbols cmpT.outputContext lhs
      let rhsT ← typecheckWith symbols cmpT.outputContext rhs
      let ⟨htag⟩ ← ensure (lhsT.tag = rhsT.tag) "Branch arms must have the same type"
      let ⟨hctx⟩ ← ensure (lhsT.outputContext = rhsT.outputContext)
        "Branch arms must leave the stack in the same state"
      let rhsExpr := recastCtx hctx.symm (recast htag.symm rhsT.expr)
      return ⟨lhsT.tag, lhsT.outputContext, .branch cmpExpr lhsT.expr rhsExpr⟩
  | .call functionName arguments => do
      let some slot := symbols.find? functionName
        | Except.error s!"Unknown function: {functionName}"
      let sig := (symbols.get slot).2
      let rec go (args : List Expr) (expected : List Tag) (ctx : StackContext) :
          Except String (Σ ctx' : StackContext, CheckedArgs symbols ctx expected ctx') :=
        match args, expected with
        | [], [] => Except.ok ⟨ctx, .nil⟩
        | [], _ :: _ => Except.error "Too few arguments in call"
        | _ :: _, [] => Except.error "Too many arguments in call"
        | arg :: args, expectedTag :: expected => do
            let argT ← typecheckWith symbols ctx arg
            let ⟨h⟩ ← ensure (argT.tag = expectedTag)
              "Call argument type does not match the function signature"
            let ⟨ctx', rest⟩ ← go args expected argT.outputContext
            let argExpr := recast h argT.expr
            return ⟨ctx', .cons argExpr rest⟩
      let ⟨ctx', checkedArgs⟩ ← go arguments sig.inputs ctx
      let ⟨hout⟩ ← ensure (sig.output ≠ .undefined) "Function output type cannot be undefined"
      let ref : FunctionReference symbols :=
        { debug_name := functionName, function_slot := slot }
      return ⟨sig.output, ctx', .call ref checkedArgs hout⟩

public def typecheckFunction (symbols : EnvironmentSymbols) (sig : FunctionSignature)
    (body : Expr) : Except String (CheckedFunction symbols sig) := do
  let typed ← typecheckWith symbols sig.inputs body
  let ⟨h⟩ ← ensure (typed.tag = sig.output)
    "Function body does not match its declared output type"
  let bodyExpr := recast h typed.expr
  return ⟨typed.outputContext, bodyExpr⟩

end Typecheck
