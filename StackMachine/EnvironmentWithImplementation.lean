module

public import StackMachine.Environment
public import StackMachine.CheckedFunction
public import StackMachine.BaseLang
public import StackMachine.AlignedImplementation
public import StackMachine.Typecheck

open BaseLang
open Environment
open CheckedLang
open CheckedFunction
open Typecheck

namespace Implementation

public structure CheckedImplementation (symbols : EnvironmentSymbols) where
  slot : Fin symbols.size
  function : CheckedFunction symbols (symbols.get slot).2

public structure EnvironmentWithImplementation (symbols : EnvironmentSymbols) where
  implementations : Vector (CheckedImplementation symbols) symbols.size
  h_slot : ∀ (i : Fin symbols.size),
    (implementations[i.val]'i.isLt).slot = i

private def AlignedImplementations.toEnvironment {symbols : EnvironmentSymbols}
    (aligned : AlignedImplementations symbols (CheckedImplementation symbols)
      (fun impl => impl.slot) symbols.size (Nat.le_refl _)) :
    EnvironmentWithImplementation symbols :=
  { implementations := aligned.implementations
    h_slot := by
      intro i
      have h := aligned.h_slot i
      simpa [Fin.eta] using h }

private def buildCheckedImplementation (symbols : EnvironmentSymbols) (bodies : Array Expr)
    (h_size : bodies.size = symbols.size)
    (buildFunction : (slot : Fin symbols.size) → Expr →
      Except String (CheckedFunction symbols (symbols.get slot).2))
    (slot : Fin symbols.size) :
    Except String { impl : CheckedImplementation symbols // impl.slot = slot } := do
  let body := bodies[slot.val]'(by simp [h_size])
  let checked ← buildFunction slot body
  return ⟨⟨slot, checked⟩, rfl⟩

public def EnvironmentWithImplementation.get {symbols : EnvironmentSymbols}
    (env : EnvironmentWithImplementation symbols) (slot : Fin symbols.size)
    : CheckedFunction symbols (symbols.get slot).2 :=
  have hslot : (env.implementations[slot.val]'slot.isLt).slot = slot :=
    env.h_slot slot
  hslot ▸ (env.implementations[slot.val]'slot.isLt).function

public def EnvironmentWithImplementation.buildWith (symbols : EnvironmentSymbols) (bodies : Array Expr)
    (h_size : bodies.size = symbols.size)
    (buildFunction : (slot : Fin symbols.size) → Expr →
      Except String (CheckedFunction symbols (symbols.get slot).2)) :
    Except String (EnvironmentWithImplementation symbols) := do
  let aligned ← buildAlignedImplementations
    (fun impl : CheckedImplementation symbols => impl.slot)
    (buildCheckedImplementation symbols bodies h_size buildFunction)
    symbols.size (Nat.le_refl _)
  return aligned.toEnvironment

public def EnvironmentWithImplementation.build (symbols : EnvironmentSymbols) (bodies : Array Expr)
    (h_size : bodies.size = symbols.size) : Except String (EnvironmentWithImplementation symbols) :=
  EnvironmentWithImplementation.buildWith symbols bodies h_size
    (fun slot body => Typecheck.typecheckFunction symbols (symbols.get slot).2 body)

end Implementation
