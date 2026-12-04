module

public import StackMachine.RuntimeStack.Basic
public import StackMachine.RuntimeStack.Operations

open Value
open CheckedLang

namespace RuntimeStack

public def RuntimeStack.undefined {ctx : StackContext} (rest : RuntimeStack ctx) :
    RuntimeStack (.undefined :: ctx) where
  cells := #[Cell.undefined] ++ rest.slice
  top := 0
  h_bounds := by
    simp [Array.size_append, RuntimeStack.slice.lengthMatchesContext]
    omega
  h_tags := by
    intro i hi
    cases i with
    | zero =>
        refine ⟨Cell.undefined, ?_, ?_⟩
        · rw [Array.getElem?_append_left (by simp)]
          simp
        · simp [Cell.tagAgrees]
    | succ j =>
        have hj : j < ctx.length := by simpa using hi
        obtain ⟨cell, hcell, htag⟩ := rest.h_tags j hj
        have hcell' : rest.slice[j]? = some cell := by
          rw [RuntimeStack.slice.indicesMapCorrectly rest hj]
          exact hcell
        refine ⟨cell, ?_, ?_⟩
        · rw [Array.getElem?_append_right]
          · simpa using hcell'
          · simp
        · simpa using htag

public theorem RuntimeStack.nonempty : (ctx : StackContext) → Nonempty (RuntimeStack ctx)
  | [] => ⟨RuntimeStack.nil⟩
  | .undefined :: ctx =>
      let ⟨rest⟩ := RuntimeStack.nonempty ctx
      ⟨RuntimeStack.undefined rest⟩
  | .unit :: ctx =>
      let ⟨rest⟩ := RuntimeStack.nonempty ctx
      ⟨RuntimeStack.value .unitVal rest⟩
  | .i32 :: ctx =>
      let ⟨rest⟩ := RuntimeStack.nonempty ctx
      ⟨RuntimeStack.value (.i32Val 0) rest⟩
  | .f32 :: ctx =>
      let ⟨rest⟩ := RuntimeStack.nonempty ctx
      ⟨RuntimeStack.value (.f32Val 0) rest⟩
  | .bool :: ctx =>
      let ⟨rest⟩ := RuntimeStack.nonempty ctx
      ⟨RuntimeStack.value (.boolVal false) rest⟩

public instance : (ctx : StackContext) → Nonempty (RuntimeStack ctx) :=
  RuntimeStack.nonempty

end RuntimeStack
