import Common.Checkpoint.Expressions
import Lean.Util.Sorry
import Lean.Util.FoldConsts

/-! Load a closed mathematical declaration table with Lean’s checked
declaration API. The kernel checks each theorem and definition against
its actual imported prerequisites. -/

namespace WP.CheckpointRecovery

open Lean Elab Term

private def hintFromParts (tag : String) (height : Nat) : Except String ReducibilityHints :=
  match tag with
  | "abbrev" => pure .abbrev
  | "opaque" => pure .opaque
  | "regular" => pure (.regular height.toUInt32)
  | _ => .error s!"Invalid reducibility hint {tag}"

private def decodeDeclaration (terms : Array Expr) (row : Json) :
    Except String ConstantInfo := do
  let #[.str kind, start, count, .str tag, height] ← row.getArr? |
    .error "Invalid declaration record"
  let i ← start.getNat?
  let n ← count.getNat?
  let some (.const name us) := terms[i]? | .error "Malformed name"
  let levels ← us.mapM fun
    | .param u => pure u
    | _ => .error "Malformed universe parameters"
  let some type := terms[i + 1]? | .error "Missing type"
  let some value := terms[i + 2]? | .error "Missing value"
  let all ← (List.range n).mapM fun j => do
    let some (.const member []) := terms[i + 3 + j]? |
      .error "Malformed mutual name"
    return member
  match kind with
  | "theorem" => pure (.thmInfo { name, levelParams := levels, type, value, all })
  | "definition" =>
    let hints ← hintFromParts tag (← height.getNat?)
    pure (.defnInfo { name, levelParams := levels, type, value, all, hints, safety := .safe })
  | _ => .error s!"Unsupported kind {kind}"

private def check (original : ConstantInfo) : TermElabM Unit := do
  if original.type.hasSorry || (original.value? (allowOpaque := true)).any Expr.hasSorry then
    throwError "Direct admission in checkpoint declaration {original.name}"
  if let some current := (← getEnv).find? original.name then
    if current.levelParams != original.levelParams || current.type != original.type then
      throwError "Different checkpoint declaration already exists at {original.name}"
    match current, original with
    | .thmInfo _, .thmInfo _ => pure ()
    | .defnInfo lhs, .defnInfo rhs =>
      if lhs != rhs then throwError "Different definition already exists at {original.name}"
    | _, _ => throwError "Different declaration kind at {original.name}"
    return
  match original with
  | .thmInfo val => Lean.addDecl (.thmDecl val)
  | .defnInfo val => Lean.addDecl (.defnDecl val)
  | _ => throwError "Unsupported declaration {original.name}"

private def decode (raw : String) : Except String (Array ConstantInfo) := do
  let #[.str "wp-checkpoint-declarations-v1", declarations, expressions] ←
    (← Json.parse raw).getArr? | .error "Invalid checkpoint header"
  let terms ← ExpressionCodec.decode expressions
  (← declarations.getArr?).mapM (decodeDeclaration terms)

/-- Check each recovered proof or definition with the Lean kernel in the
current module, after the earlier declarations it uses. -/
def replay (raw : String) : TermElabM Unit := do
  let mut remaining := (← IO.ofExcept (decode raw)).toList
  while !remaining.isEmpty do
    let mut later := []
    for c in remaining do
      let env ← getEnv
      if c.getUsedConstantsAsSet.toList.all (fun n => (env.find? n).isSome) then
        check c
      else
        later := c :: later
    if later.length == remaining.length then
      let env ← getEnv
      for c in later do
        let missing := c.getUsedConstantsAsSet.toList.filter (fun n => (env.find? n).isNone)
        logInfo m!"{c.name} requires {missing}"
      throwError "Unable to order the checked declarations"
    remaining := later.reverse

end WP.CheckpointRecovery
