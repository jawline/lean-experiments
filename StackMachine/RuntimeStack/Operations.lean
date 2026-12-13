module

public import StackMachine.RuntimeStack.Cell
public import StackMachine.RuntimeStack.Basic

open Value
open CheckedLang

namespace RuntimeStack

public def RuntimeStack.nil : RuntimeStack [] where
  cells := #[]
  top := 0
  h_bounds := by simp
  h_tags := by
    intro i hi
    simp at hi

public def RuntimeStack.cons (head : Cell) {ctx : StackContext} (rest : RuntimeStack ctx) :
    RuntimeStack (Cell.tag head :: ctx) where
  cells := #[head] ++ rest.slice
  top := 0
  h_bounds := by
    simp [Array.size_append, RuntimeStack.slice.lengthMatchesContext]
    omega
  h_tags := by
    intro i hi
    cases i with
    | zero =>
        refine ⟨head, ?_, ?_⟩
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

public def RuntimeStack.value {ctx : StackContext} {tag : Tag} (v : Value tag)
    (rest : RuntimeStack ctx) : RuntimeStack (tag :: ctx) :=
  RuntimeStack.cons (.value tag v) rest

public def Cell.get {tag : Tag} (c : Cell) (h : Cell.tag c = tag)
    (hne : tag ≠ .undefined) : Value tag :=
  match c with
  | .undefined =>
      have h' : tag = .undefined := by simpa [Cell.tag] using h.symm
      (hne h').elim
  | .value tag' v =>
      h ▸ v

public def RuntimeStack.get {ctx : StackContext} (stack : RuntimeStack ctx) (n : Nat)
    (tag : Tag) (hget : ctx[n]? = some tag) (hne : tag ≠ .undefined) : Value tag :=
  let hn : n < ctx.length := (List.getElem?_eq_some_iff.mp hget).choose
  let hlt : stack.top + n < stack.cells.size := by
    have hbounds := stack.h_bounds
    omega
  let c := stack.cells[stack.top + n]'hlt
  have hcell : Cell.tag c = tag := by
    obtain ⟨cell, hcell, htag⟩ := stack.h_tags n hn
    have hc : cell = c := by
      have h1 : stack.cells[stack.top + n]? = some c := Array.getElem?_eq_getElem hlt
      rw [h1] at hcell
      exact (Option.some.inj hcell).symm
    rw [hc] at htag
    rw [hget] at htag
    rcases htag with h | h
    · exact (hne h).elim
    · exact h
  Cell.get c hcell hne

public def RuntimeStack.set {ctx : StackContext} (stack : RuntimeStack ctx) (n : Nat)
    (tag : Tag) (v : Value tag) (hn : n < ctx.length) :
    RuntimeStack (ctx.set n tag) :=
  let hlt : stack.top + n < stack.cells.size := by
    have hbounds := stack.h_bounds
    omega
  let newCell : Cell := .value tag v
  let cells' := stack.cells.set (stack.top + n) newCell hlt
  have h_bounds' : stack.top + (ctx.set n tag).length ≤ cells'.size := by
    rw [List.length_set, Array.size_set hlt]
    exact stack.h_bounds
  have h_tags' : ∀ (i : Nat), i < (ctx.set n tag).length →
      ∃ cell, cells'[stack.top + i]? = some cell ∧ Cell.tagAgrees (ctx.set n tag)[i]? cell := by
    intro i hi
    have hi_ctx : i < ctx.length := by simpa [List.length_set] using hi
    by_cases hin : i = n
    · subst hin
      refine ⟨newCell, ?_, ?_⟩
      · rw [Array.getElem?_set hlt]
        simp
      · rw [List.getElem?_set_self hn]
        simp [Cell.tagAgrees, newCell, Cell.tag]
    · obtain ⟨cell, hcell, htag⟩ := stack.h_tags i hi_ctx
      have hni : n ≠ i := fun h => hin h.symm
      refine ⟨cell, ?_, ?_⟩
      · rw [Array.getElem?_set hlt]
        simp [hni]
        exact hcell
      · rw [List.getElem?_set_ne hni]
        exact htag
  ⟨cells', stack.top, h_bounds', h_tags'⟩

public def RuntimeStack.drop {ctx : StackContext} (stack : RuntimeStack ctx) (n : Nat)
    (hn : n ≤ ctx.length) : RuntimeStack (ctx.drop n) where
  cells := stack.cells
  top := stack.top + n
  h_bounds := by
    rw [List.length_drop]
    have hbounds := stack.h_bounds
    omega
  h_tags := by
    intro i hi
    have hi_ctx : n + i < ctx.length := by
      have hlen : (ctx.drop n).length = ctx.length - n := List.length_drop
      rw [hlen] at hi
      omega
    obtain ⟨cell, hcell, htag⟩ := stack.h_tags (n + i) hi_ctx
    have hindex : stack.top + n + i = stack.top + (n + i) := by omega
    refine ⟨cell, ?_, ?_⟩
    · rw [hindex]
      exact hcell
    · rw [List.getElem?_drop]
      exact htag

public def RuntimeStack.deallocate {ctx : StackContext} (stack : RuntimeStack ctx) (n : Nat)
    (hn : n ≤ ctx.length) : RuntimeStack (ctx.drop n) :=
  RuntimeStack.drop stack n hn

public def RuntimeStack.append {ctx1 ctx2 : StackContext} (s1 : RuntimeStack ctx1)
    (s2 : RuntimeStack ctx2) : RuntimeStack (ctx1 ++ ctx2) where
  cells := s1.slice ++ s2.slice
  top := 0
  h_bounds := by
    simp [Array.size_append, RuntimeStack.slice.lengthMatchesContext, List.length_append]
  h_tags := by
    intro i hi
    by_cases hi1 : i < ctx1.length
    · obtain ⟨cell, hcell, htag⟩ := s1.h_tags i hi1
      have hcell' : s1.slice[i]? = some cell := by
        rw [RuntimeStack.slice.indicesMapCorrectly s1 hi1]
        exact hcell
      refine ⟨cell, ?_, ?_⟩
      · rw [Array.getElem?_append_left]
        · simpa using hcell'
        · simpa [RuntimeStack.slice.lengthMatchesContext] using hi1
      · rw [List.getElem?_append_left hi1]
        exact htag
    · have hge : ctx1.length ≤ i := Nat.le_of_not_gt hi1
      have hi2 : i - ctx1.length < ctx2.length := by
        have hi_len : i < (ctx1 ++ ctx2).length := hi
        rw [List.length_append] at hi_len
        omega
      obtain ⟨cell, hcell, htag⟩ := s2.h_tags (i - ctx1.length) hi2
      have hcell' : s2.slice[i - ctx1.length]? = some cell := by
        rw [RuntimeStack.slice.indicesMapCorrectly s2 hi2]
        exact hcell
      refine ⟨cell, ?_, ?_⟩
      · rw [Array.getElem?_append_right]
        · simpa [RuntimeStack.slice.lengthMatchesContext] using hcell'
        · simpa [RuntimeStack.slice.lengthMatchesContext] using hge
      · rw [List.getElem?_append_right hge]
        exact htag

public def RuntimeStack.undefinedStack (n : Nat) :
    RuntimeStack (List.replicate n Tag.undefined) where
  cells := Array.replicate n Cell.undefined
  top := 0
  h_bounds := by simp
  h_tags := by
    intro i hi
    have hi' : i < n := by simpa using hi
    refine ⟨Cell.undefined, ?_, ?_⟩
    · rw [Array.getElem?_replicate]
      simp [hi']
    · rw [List.getElem?_replicate]
      simp [hi', Cell.tagAgrees]

public def RuntimeStack.allocate {ctx : StackContext} (stack : RuntimeStack ctx) (n : Nat) :
    RuntimeStack (List.replicate n Tag.undefined ++ ctx) :=
  if h : n ≤ stack.top then
    let h_bounds : stack.top - n + (List.replicate n Tag.undefined ++ ctx).length
        ≤ stack.cells.size := by
      rw [List.length_append, List.length_replicate]
      have hbounds := stack.h_bounds
      omega
    let h_tags : ∀ (i : Nat), i < (List.replicate n Tag.undefined ++ ctx).length →
        ∃ cell, stack.cells[stack.top - n + i]? = some cell ∧
          Cell.tagAgrees (List.replicate n Tag.undefined ++ ctx)[i]? cell := by
      intro i hi
      by_cases hin : i < n
      · have hlt : stack.top - n + i < stack.cells.size := by
          have hbounds := stack.h_bounds
          omega
        refine ⟨stack.cells[stack.top - n + i]'hlt, ?_, ?_⟩
        · exact Array.getElem?_eq_getElem hlt
        · rw [List.getElem?_append_left (by simpa using hin)]
          rw [List.getElem?_replicate]
          simp [hin, Cell.tagAgrees]
      · have hge : n ≤ i := Nat.le_of_not_gt hin
        let j := i - n
        have hj : j < ctx.length := by
          have hi_len : i < n + ctx.length := by
            simpa [List.length_replicate, List.length_append] using hi
          omega
        obtain ⟨cell, hcell, htag⟩ := stack.h_tags j hj
        have hindex : stack.top - n + i = stack.top + j := by omega
        refine ⟨cell, ?_, ?_⟩
        · rw [hindex]
          exact hcell
        · have hctx : (List.replicate n Tag.undefined ++ ctx)[i]? = ctx[j]? := by
            rw [List.getElem?_append_right (by simpa using hge)]
            rw [List.length_replicate]
          rw [hctx]
          exact htag
    { cells := stack.cells
      top := stack.top - n
      h_bounds := h_bounds
      h_tags := h_tags }
  else
    RuntimeStack.append (RuntimeStack.undefinedStack n) stack

end RuntimeStack
