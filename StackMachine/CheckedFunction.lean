module

public import StackMachine.Environment
public import StackMachine.StackContext
public import StackMachine.CheckedExpr

open Environment
open CheckedLang

namespace CheckedFunction

public structure CheckedFunction (symbols : EnvironmentSymbols) (sig : FunctionSignature) where
  outputContext : StackContext
  body : CheckedExpr symbols sig.inputs sig.output outputContext

end CheckedFunction
