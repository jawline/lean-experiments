module

public import StackMachine.Value
public import StackMachine.Environment
public import StackMachine.StackContext

open Value
open CheckedLang

public inductive Cell where
  | undefined : Cell
  | value (tag : Tag) (v : Value tag) : Cell

@[expose]
public def Cell.tag : Cell → Tag
  | .undefined => .undefined
  | .value tag _ => tag

@[expose] public def Cell.tagAgrees : Option Tag → Cell → Prop
  | none, _ => False
  | some tag, cell => tag = .undefined ∨ Cell.tag cell = tag
