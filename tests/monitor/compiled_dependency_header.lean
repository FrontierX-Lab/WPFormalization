import Lean.Elab.Import

open Lean

private def parseHeader (text : String) : IO (Bool × Array Import × Bool) := do
  let (header, _, messages) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext text "fixture.lean")
  return (Lean.Elab.HeaderSyntax.isModule header, Lean.Elab.headerToImports header, messages.hasErrors)

private def check (b : Bool) (msg : String) : IO Unit := do
  unless b do throw <| IO.userError msg

#eval do
  let (isModule, imports, errors) ← parseHeader "import A\n"
  check (!errors && !isModule && imports.size == 3) "implicit two Init imports"
  check (imports[0]!.module == `Init && !imports[0]!.isMeta && imports[1]!.isMeta)
    "Init runtime/meta flags"
  check (imports[2]!.module == `A && imports[2]!.isExported && !imports[2]!.importAll)
    "ordinary non-module import"
  let (isModule, imports, errors) ← parseHeader
    "module\npublic import A\nmeta import B\nimport all C\n"
  check (!errors && isModule && imports.size == 5) "module header and implicit Init"
  check (imports[2]!.isExported && !imports[2]!.isMeta) "public import"
  check (!imports[3]!.isExported && imports[3]!.isMeta) "private meta import"
  check (!imports[4]!.isExported && imports[4]!.importAll) "private import all"
  let (_, imports, errors) ← parseHeader "module\nprelude\n/- outer /- inner -/ -/\nimport A\n"
  check (!errors && imports.size == 1) "prelude and nested comments"
  let (_, _, errors) ← parseHeader "module\npublic import all A\n"
  check errors "illegal flags must not be normalized away"
  let (_, _, errors) ← parseHeader "public import A\n"
  check errors "non-module public import must be rejected"
  IO.println "PASS header fixtures: implicit Init/module/prelude/public/meta/all/errors"
