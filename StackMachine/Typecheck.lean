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

public def ensureBinOp (op : BinOp) (lhs rhs : Tag)
    : Except String (PLift (lhs = rhs ∧ op.is_legal_operation_for_type lhs = true)) := do
  let ⟨h⟩ ← ensure (lhs = rhs) "Binary operation is illegal on values of different types"
  let ⟨q⟩ ← ensure (op.is_legal_operation_for_type lhs = true) "Binary operation is illegal on this type"
  return ⟨⟨h, q⟩⟩

public def constructBinOp (symbols : EnvironmentSymbols) (op : BinOp) {ctx : StackContext}
    (lhs : TypedExpr symbols ctx) (rhs : TypedExpr symbols lhs.outputContext)
    : Except String (TypedExpr symbols ctx) := do
  let ⟨h, q⟩ ← ensureBinOp op lhs.tag rhs.tag
  let rhsExpr : CheckedExpr symbols lhs.outputContext lhs.tag rhs.outputContext :=
    h.symm ▸ rhs.expr
  return ⟨op.resultTag lhs.tag, rhs.outputContext, .binOp op lhs.expr rhsExpr q⟩

public def typecheckWith (symbols : EnvironmentSymbols) (ctx : StackContext) :
    Expr → Except String (TypedExpr symbols ctx)
  | .atom (tag := tag) val => Except.ok ⟨tag, ctx, .atom val⟩
  | .allocate n =>
      Except.ok ⟨.unit, List.replicate n .undefined ++ ctx, .allocate n⟩
  | .deallocate n =>
      if h : n ≤ ctx.length then
        Except.ok ⟨.unit, ctx.drop n, .deallocate n h⟩
      else
        Except.error "Deallocate exceeds the current frame size"
  | .get n =>
      match h : ctx[n]? with
      | none => Except.error "Get index is out of bounds"
      | some tag =>
          if hne : tag = .undefined then
            Except.error "Get on an undefined cell"
          else
            Except.ok ⟨tag, ctx, .get n h hne⟩
  | .set n e => do
      let eT ← typecheckWith symbols ctx e
      if hn : n < eT.outputContext.length then
        Except.ok ⟨.unit, eT.outputContext.set n eT.tag, .set n eT.expr hn⟩
      else
        Except.error "Set index is out of bounds"
  | .binOp op lhs rhs => do
      let lhsT ← typecheckWith symbols ctx lhs
      let rhsT ← typecheckWith symbols lhsT.outputContext rhs
      constructBinOp symbols op lhsT rhsT
  | .branch cmp lhs rhs => do
      let cmpT ← typecheckWith symbols ctx cmp
      let ⟨hbool⟩ ← ensure (cmpT.tag = .bool) "Branch condition must be a bool"
      let cmpExpr : CheckedExpr symbols ctx .bool cmpT.outputContext := hbool ▸ cmpT.expr
      let lhsT ← typecheckWith symbols cmpT.outputContext lhs
      let rhsT ← typecheckWith symbols cmpT.outputContext rhs
      let ⟨htag⟩ ← ensure (lhsT.tag = rhsT.tag) "Branch arms must have the same type"
      let ⟨hctx⟩ ← ensure (lhsT.outputContext = rhsT.outputContext)
        "Branch arms must leave the stack in the same state"
      let rhsExpr : CheckedExpr symbols cmpT.outputContext lhsT.tag lhsT.outputContext :=
        htag.symm ▸ hctx.symm ▸ rhsT.expr
      return ⟨lhsT.tag, lhsT.outputContext, .branch cmpExpr lhsT.expr rhsExpr⟩
  | .call functionName arguments => do
      let slot ← match symbols.find? functionName with
        | some slot => Except.ok slot
        | none => Except.error s!"Unknown function: {functionName}"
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
            let argExpr : CheckedExpr symbols ctx expectedTag argT.outputContext :=
              h ▸ argT.expr
            return ⟨ctx', .cons argExpr rest⟩
      let ⟨ctx', checkedArgs⟩ ← go arguments sig.inputs ctx
      let ⟨hout⟩ ← ensure (sig.output ≠ .undefined) "Function output type cannot be undefined"
      let ref : FunctionReference symbols :=
        { debug_name := functionName, function_slot := slot }
      return ⟨sig.output, ctx', .call ref checkedArgs hout⟩

public def typecheck (symbols : EnvironmentSymbols) (e : Expr) (ctx : StackContext := [])
    : Except String (TypedExpr symbols ctx) :=
  typecheckWith symbols ctx e

public def typecheckIn (symbols : EnvironmentSymbols) (e : Expr) (ctx : StackContext := [])
    : Except String (TypedExpr symbols ctx) :=
  typecheckWith symbols ctx e


public def typecheckFunction (symbols : EnvironmentSymbols) (sig : FunctionSignature)
    (body : Expr) : Except String (CheckedFunction symbols sig) := do
  let typed ← typecheckWith symbols sig.inputs body
  let ⟨h⟩ ← ensure (typed.tag = sig.output)
    "Function body does not match its declared output type"
  let bodyExpr : CheckedExpr symbols sig.inputs sig.output typed.outputContext :=
    h ▸ typed.expr
  return ⟨typed.outputContext, bodyExpr⟩

end Typecheck
