module

public import StackMachine.RuntimeStack.Basic
public import StackMachine.RuntimeStack.Operations

open Value
open CheckedLang

namespace RuntimeStack

public def RuntimeStack.undefined {ctx : StackContext} (rest : RuntimeStack ctx) :
    RuntimeStack (.undefined :: ctx) :=
  RuntimeStack.cons .undefined rest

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
