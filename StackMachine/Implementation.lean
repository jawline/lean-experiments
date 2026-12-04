module

public import StackMachine.Value
public import StackMachine.Environment
public import StackMachine.CheckedExpr
public import StackMachine.BaseLang
public import StackMachine.StackContext
public import StackMachine.RuntimeStack

open Value
open Environment
open CheckedExpr
open CheckedLang

namespace Implementation


public structure CheckedFunction (symbols : EnvironmentSymbols) (sig : FunctionSignature) where
  outputContext : StackContext
  body : CheckedExpr symbols sig.inputs sig.output outputContext

public structure CheckedImplementation (symbols : EnvironmentSymbols) where
  slot : Fin symbols.size
  function : CheckedFunction symbols (symbols.get slot).2



public structure EnvironmentWithImplementation (symbols : EnvironmentSymbols) where
  implementations : Vector (CheckedImplementation symbols) symbols.size
  h_slot : ∀ (i : Fin symbols.size),
    (implementations[i.val]'i.isLt).slot = i

public structure AlignedImplementations (symbols : EnvironmentSymbols) (Impl : Type)
    (slotOf : Impl → Fin symbols.size) (n : Nat) (h_n : n ≤ symbols.size) where
  implementations : Vector Impl n
  h_slot : ∀ (i : Fin n),
    slotOf (implementations[i.val]'i.isLt) =
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt h_n⟩

private def AlignedImplementations.toEnvironment {symbols : EnvironmentSymbols}
    (aligned : AlignedImplementations symbols (CheckedImplementation symbols)
      (fun impl => impl.slot) symbols.size (Nat.le_refl _)) :
    EnvironmentWithImplementation symbols :=
  { implementations := aligned.implementations
    h_slot := by
      intro i
      have h := aligned.h_slot i
      simpa [Fin.eta] using h }

public def buildAlignedImplementations {symbols : EnvironmentSymbols} {Impl : Type}
    (slotOf : Impl → Fin symbols.size)
    (build : (slot : Fin symbols.size) →
      Except String { impl : Impl // slotOf impl = slot }) :
    (n : Nat) → (h_n : n ≤ symbols.size) →
      Except String (AlignedImplementations symbols Impl slotOf n h_n)
  | 0, _h_n => Except.ok
      { implementations := Vector.mk #[] rfl
        h_slot := by intro i; exact i.elim0 }
  | n + 1, h_n => do
      let prev ← buildAlignedImplementations slotOf build n
        (Nat.le_of_succ_le h_n)
      let hn : n < symbols.size := Nat.lt_of_succ_le h_n
      let slot : Fin symbols.size := ⟨n, hn⟩
      let ⟨implementation, hslot⟩ ← build slot
      let implementations := prev.implementations.push implementation
      return ({
        implementations := implementations
        h_slot := by
          intro i
          by_cases hi : i.val < n
          · have hget : (implementations[i.val]'i.isLt) =
                prev.implementations[i.val]'hi := by
              simp [implementations, Vector.getElem_push_lt, hi]
            rw [hget]
            have hprev := prev.h_slot ⟨i.val, hi⟩
            rw [hprev]
          · obtain ⟨iv, hiv⟩ := i
            have hival : iv = n := Nat.eq_of_lt_succ_of_not_lt hiv hi
            have hget : (implementations[iv]'hiv) = implementation := by
              subst hival
              simp [implementations, Vector.getElem_push_eq]
            rw [hget]
            rw [hslot]
            apply Fin.ext
            exact hival.symm
      } : AlignedImplementations symbols Impl slotOf (n + 1) h_n)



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


end Implementation
