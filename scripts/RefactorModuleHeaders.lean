import Lean.Elab.Import
import Lean.Data.Json

open Lean Parser

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw <| IO.userError "Expected a list of source paths"
  let paths := (← IO.FS.readFile manifest).splitOn "\n" |>.filter (!·.isEmpty)
  for path in paths do
    let input ← IO.FS.readFile path
    let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext input path)
    if messages.hasErrors then
      let errors ← messages.toList.mapM (·.toString)
      throw <| IO.userError <| "\n".intercalate errors
    let isModule := Lean.Elab.HeaderSyntax.isModule header
    let imports := Lean.Elab.headerToImports header (includeInit := false)
    let importSyntax := header.raw[2].getArgs
    unless importSyntax.size == imports.size do
      throw <| IO.userError s!"Unexpected import list for {path}"
    let rows ← (importSyntax.zip imports).mapM fun (node, edge) => do
      let name := node[4]
      unless name.isIdent && name.getId == edge.module do
        throw <| IO.userError s!"Unexpected import syntax for {path}: {repr node}, module {edge.module}"
      let some range := name.getRange? | throw <| IO.userError s!"Missing import range for {path}"
      return Json.mkObj [
        ("module", toJson edge.module.toString), ("start", toJson range.start.byteIdx),
        ("end", toJson range.stop.byteIdx), ("public", toJson edge.isExported),
        ("meta", toJson edge.isMeta), ("all", toJson edge.importAll)]
    IO.println <| (Json.mkObj [
      ("path", toJson path), ("module", toJson isModule), ("prelude", toJson (!header.raw[1].isNone)),
      ("imports", toJson rows)]).compress
