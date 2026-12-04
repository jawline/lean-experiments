module

public import StackMachine.Value
public import StackMachine.Environment
public import StackMachine.StackContext
public import StackMachine.RuntimeStack.Cell

open Value
open CheckedLang

public structure RuntimeStack (ctx : StackContext) where
  cells : Array Cell
  top : Nat
  h_bounds : top + ctx.length ≤ cells.size
  h_tags : ∀ (i : Nat), i < ctx.length →
    ∃ cell, cells[top + i]? = some cell ∧ Cell.tagAgrees ctx[i]? cell

public def RuntimeStack.slice {ctx : StackContext} (stack : RuntimeStack ctx) : Array Cell :=
  stack.cells.extract stack.top (stack.top + ctx.length)

public theorem RuntimeStack.slice.lengthMatchesContext {ctx : StackContext} (stack : RuntimeStack ctx) :
    stack.slice.size = ctx.length := by
  rw [RuntimeStack.slice, Array.size_extract]
  have hmin : min (stack.top + ctx.length) stack.cells.size = stack.top + ctx.length :=
    Nat.min_eq_left stack.h_bounds
  rw [hmin]
  omega

public theorem RuntimeStack.slice.indicesMapCorrectly {ctx : StackContext} (stack : RuntimeStack ctx)
    {i : Nat} (hi : i < ctx.length) :
    stack.slice[i]? = stack.cells[stack.top + i]? := by
  rw [RuntimeStack.slice, Array.getElem?_extract]
  have hmin : min (stack.top + ctx.length) stack.cells.size = stack.top + ctx.length :=
    Nat.min_eq_left stack.h_bounds
  rw [hmin]
  have hsub : stack.top + ctx.length - stack.top = ctx.length := by omega
  rw [hsub]
  simp [hi]

