import Lean
import Lean.Util.CollectAxioms
import Lean.Util.Path
import Lean.Meta.CollectMVars
import Lean.Util.CollectLevelMVars

open Lean Meta Elab Command
set_option backward.isDefEq.respectTransparency false

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- The established complete metadata traversal, without a namespace filter. -/
private def metadata (ci : ConstantInfo) : Array Name × Array Expr := Id.run do
  match ci with
  | .inductInfo d => return (d.all.toArray ++ d.ctors.toArray, #[])
  | .ctorInfo d => return (#[d.induct], #[])
  | .recInfo d =>
    let mut names := d.all.toArray
    let mut exprs := #[]
    for r in d.rules do names := names.push r.ctor; exprs := exprs.push r.rhs
    return (names, exprs)
  | .defnInfo d => return (d.all.toArray, #[])
  | .thmInfo d => return (d.all.toArray, #[])
  | .opaqueInfo d => return (d.all.toArray, #[])
  | _ => return (#[], #[])

private def exprFingerprint (e : Expr) : String := toString (hash e)

private def scalarMetadata (ci : ConstantInfo) : Json := Json.mkObj <| match ci with
  | .axiomInfo d => [("unsafe",toJson d.isUnsafe)]
  | .defnInfo d => [("safety",toJson (reprStr d.safety)),("hints",match d.hints with
      | .opaque => Json.arr #[.str "opaque"]
      | .abbrev => Json.arr #[.str "abbrev"]
      | .regular h => Json.arr #[.str "regular",toJson h.toNat])]
  | .opaqueInfo d => [("unsafe",toJson d.isUnsafe)]
  | .inductInfo d => [("numParams",toJson d.numParams),("numIndices",toJson d.numIndices),
      ("numNested",toJson d.numNested),("isRec",toJson d.isRec),
      ("unsafe",toJson d.isUnsafe),("isReflexive",toJson d.isReflexive)]
  | .ctorInfo d => [("cidx",toJson d.cidx),("numParams",toJson d.numParams),
      ("numFields",toJson d.numFields),("unsafe",toJson d.isUnsafe)]
  | .recInfo d => [("numParams",toJson d.numParams),("numIndices",toJson d.numIndices),
      ("numMotives",toJson d.numMotives),("numMinors",toJson d.numMinors),
      ("nfields",toJson (d.rules.map (·.nfields))),("k",toJson d.k),("unsafe",toJson d.isUnsafe)]
  | .quotInfo d => [("kind",toJson (match d.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))]
  | _ => []

private def checkSafe (ci : ConstantInfo) : CommandElabM Unit := do
  if ci.isUnsafe then throwError "Unsafe kernel declaration of any kind: {ci.name}"
  if let .defnInfo d := ci then
    unless d.safety == .safe do
      throwError "Unsafe or unregistered partial definition: {ci.name}"
  if let .axiomInfo _ := ci then
    unless #[`propext, `Classical.choice, `Quot.sound].contains ci.name do
      throwError "Nonstandard mathematical axiom: {ci.name}"
  if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) ||
      (metadata ci).2.any (·.hasSorry) then throwError "Admission in type/value/metadata: {ci.name}"

private def references (ci : ConstantInfo) : Array Name := Id.run do
  let md := metadata ci
  let mut used := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]) ++ md.1
  for e in md.2 do used := used ++ e.getUsedConstants
  return used

private def walk (env : Environment) (cache : IO.Ref (Std.HashMap Name (Array Name)))
    (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unresolved complete metadata dependency {n}"
    checkSafe ci
    let used ← match (← cache.get)[n]? with
      | some refs => Pure.pure refs
      | none => do
        let refs := references ci
        cache.modify (·.insert n refs)
        Pure.pure refs
    todo := todo ++ used
  return seen


private def expressionOptionEqual : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => Expr.equal a b
  | _, _ => false

private def metadataEqual (a b : ConstantInfo) : Bool := Id.run do
  let x := metadata a
  let y := metadata b
  if x.1 != y.1 || x.2.size != y.2.size then return false
  for i in [:x.2.size] do
    unless Expr.equal x.2[i]! y.2[i]! do return false
  return true

private def reachableChecked (cache : IO.Ref (Std.HashMap Name (Array Name)))
    (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some used := (← cache.get)[n]?
      | throwError "Subset role/type traversal escaped the single checked closure: {n}"
    todo := todo ++ used
  return seen


/-- The already accepted CCH constructor-tagged raw Name encoding. -/
private def safeNameKey : Name → String
  | .anonymous => "a"
  | .str p s => "s" ++ toString s.length ++ ":" ++ s ++ safeNameKey p
  | .num p n => "n" ++ toString n ++ ":" ++ safeNameKey p

private def rawCIEqual (a b : ConstantInfo) : Bool :=
  a.name == b.name && declarationKind a == declarationKind b &&
    a.levelParams == b.levelParams && Expr.equal a.type b.type &&
    expressionOptionEqual (a.value? (allowOpaque := true)) (b.value? (allowOpaque := true)) &&
    a.isUnsafe == b.isUnsafe && metadataEqual a b && scalarMetadata a == scalarMetadata b

private def jsonField {α : Type} [FromJson α] (j : Json) (key : String) : CommandElabM α :=
  match j.getObjValAs? α key with
  | .ok value => Pure.pure value
  | .error e => throwError "Missing boundary-policy field {key}: {e}"

private def readJson (path : String) : CommandElabM Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok value => return value
  | .error e => throwError "Invalid bound JSON {path}: {e}"

private def actualOwner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map (fun idx => env.header.modules[idx]!.module)

private def physicalCI (env : Environment) (cache : IO.Ref (Std.HashMap Name ConstantInfo))
    (n owner : Name) : CommandElabM (Option ConstantInfo) := do
  if let some ci := (← cache.get)[n]? then return some ci
  let some idx := env.getModuleIdx? owner | return none
  let found := env.header.moduleData[idx]!.constants.find? (fun ci => ci.name == n)
  if let some ci := found then cache.modify (·.insert n ci)
  return found

private structure AreaBoundary where
  cchNames : Std.HashMap String (String × String) := {}
  cchOwners : Std.HashSet Name := {}
  geometryOwners : Std.HashSet Name := {}
  geometryEpochOwners : Std.HashSet Name := {}
  geometryNames : Std.HashMap String (String × String) := {}
  roleOwners : Std.HashSet Name := {}
  exactRoles : Std.HashMap Name Json := {}
  interfaceDependent : Std.HashSet Name := {}
  newDependent : Std.HashSet Name := {}
  incompleteImports : Std.HashSet Name := {}
  changedCCHImports : Std.HashSet Name := {}
  changedGeometryImports : Std.HashSet Name := {}
  rejectedRuntimeKeys : Std.HashSet String := {}

private def propagateModules (parents : Std.HashMap Name (Array Name))
    (seeds : Std.HashSet Name) : Std.HashSet Name := Id.run do
  let mut seen := seeds
  let mut todo := seeds.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    for parent in parents[n]?.getD #[] do
      if !seen.contains parent then
        seen := seen.insert parent
        todo := todo.push parent
  return seen

private def loadBoundary (env : Environment) (modules : Array Name)
    (registered : Array String) (policy : Json) : CommandElabM AreaBoundary := do
  let mut result : AreaBoundary := {}
  let rejected : Array Json ← jsonField policy "acceptedRuntimeIdentitiesExcludedFromEveryLogicalSafeStop"
  for row in rejected do
    let key : String ← jsonField row "key"
    result := {result with rejectedRuntimeKeys := result.rejectedRuntimeKeys.insert key}
  let rows : Array Json ← jsonField policy "authorizedArtifactOwners"
  for row in rows do
    let module : String ← jsonField row "module"
    let n := module.toName
    let some _ := env.getModuleIdx? n | continue
    let expected : String ← jsonField row "olean"
    let loaded ← Lean.findOLean n
    let resolved ← IO.FS.realPath loaded
    unless resolved.normalize.toString == expected do
      throwError "Accepted artifact authority is not the actually loaded owner {n}"
    let cch : Bool ← jsonField row "cch95f"
    let geometry : Bool ← jsonField row "geometry30"
    let geometryEpoch : Bool ← jsonField row "geometryEpoch"
    let exactRole : Bool ← jsonField row "exactRoleOwner"
    if cch then result := {result with cchOwners := result.cchOwners.insert n}
    if geometry then result := {result with geometryOwners := result.geometryOwners.insert n}
    if geometryEpoch then result := {result with geometryEpochOwners := result.geometryEpochOwners.insert n}
    if exactRole then result := {result with roleOwners := result.roleOwners.insert n}
  let namesPath : String ← jsonField policy "safeNamesPath"
  let namesJson ← readJson namesPath
  let names ← match namesJson.getArr? with
    | .ok xs => Pure.pure xs | .error e => throwError "Raw-name array missing: {e}"
  for row in names do
    let safe : Bool ← jsonField row "safe"
    unless safe do throwError "Non-safe entry in accepted safe-name authority"
    let key : String ← jsonField row "key"
    let kind : String ← jsonField row "kind"
    let owner : String ← jsonField row "owner"
    result := {result with cchNames := result.cchNames.insert key (kind,owner)}
  let inventory : Array Json ← jsonField policy "geometry30OwnedInventory"
  for row in inventory do
    -- A missing historical raw key cannot authorize a boundary; traverse fresh.
    let .ok key := row.getObjValAs? String "key" | continue
    let .ok kind := row.getObjValAs? String "kind" | continue
    let .ok owner := row.getObjValAs? String "actualOwner" | continue
    result := {result with geometryNames := result.geometryNames.insert key (kind,owner)}
  let roles : Array Json ← jsonField policy "exactAcceptedRoles"
  for row in roles do
    let n : String ← jsonField row "name"
    result := {result with exactRoles := result.exactRoles.insert n.toName row}
  -- Actual moduleData import headers, including meta imports; unresolved edges are gaps.
  let mut parents : Std.HashMap Name (Array Name) := {}
  let mut unknown : Std.HashSet Name := {}
  let mut changedCCH : Std.HashSet Name := {}
  let mut changedGeometry : Std.HashSet Name := {}
  for idx in [:env.header.modules.size] do
    let m := env.header.modules[idx]!
    if idx ≥ env.header.moduleData.size then
      unknown := unknown.insert m.module
      continue
    if !result.cchOwners.contains m.module then changedCCH := changedCCH.insert m.module
    if !result.geometryEpochOwners.contains m.module then
      changedGeometry := changedGeometry.insert m.module
    for imp in env.header.moduleData[idx]!.imports do
      parents := parents.insert imp.module ((parents[imp.module]?.getD #[]).push m.module)
      if (env.getModuleIdx? imp.module).isNone then unknown := unknown.insert imp.module
  let mut interfaceOwners : Std.HashSet Name := {}
  for n in registered do
    if let some owner := actualOwner env n.toName then
      interfaceOwners := interfaceOwners.insert owner
  result := {result with
    interfaceDependent := propagateModules parents interfaceOwners,
    newDependent := propagateModules parents (modules.foldl (fun s n => s.insert n) {}),
    incompleteImports := propagateModules parents unknown,
    changedCCHImports := propagateModules parents (changedCCH.union unknown),
    changedGeometryImports := propagateModules parents (changedGeometry.union unknown)}
  return result

private def matchingSafetyBoundary (env : Environment) (boundary : AreaBoundary)
    (physical : IO.Ref (Std.HashMap Name ConstantInfo)) (ci : ConstantInfo) :
    CommandElabM (Option Json) := do
  let some owner := actualOwner env ci.name | return none
  let kind := declarationKind ci
  let key := safeNameKey ci.name
  if boundary.rejectedRuntimeKeys.contains key then return none
  let cch := boundary.cchOwners.contains owner && !boundary.changedCCHImports.contains owner &&
    boundary.cchNames[key]?.any (fun x => x.1 == kind && x.2 == owner.toString)
  -- The Geometry30 authority covers its complete raw physical owner inventory.
  -- A printed inventory name alone grants no permission; exact artifact/physical CI is mandatory.
  let geometry := boundary.geometryOwners.contains owner &&
    !boundary.changedGeometryImports.contains owner &&
    boundary.geometryNames[key]?.any
      (fun x => x.1 == kind && x.2 == owner.toString)
  unless cch || geometry do return none
  let some raw ← physicalCI env physical ci.name owner | return none
  unless rawCIEqual raw ci do return none
  return some <| Json.mkObj [
    ("key",toJson key),("name",toJson ci.name.toString),("kind",toJson kind),
    ("owner",toJson owner.toString),("rawPhysicalActiveCIEqual",toJson true),
    ("acceptedArtifactEpochMatched",toJson true),
    ("authority",toJson (if cch then "CCH95f/rawName" else "accepted-canonical/complete-CI-owned-or-explicit-old-delta"))]

private def incrementalSafety (env : Environment) (boundary : AreaBoundary)
    (physical : IO.Ref (Std.HashMap Name ConstantInfo))
    (cache : IO.Ref (Std.HashMap Name (Array Name))) (roots : Array Name) :
    CommandElabM (Std.HashSet Name × Std.HashMap Name Json) := do
  let mut todo := roots
  let mut fresh : Std.HashSet Name := {}
  let mut stopped : Std.HashMap Name Json := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if fresh.contains n || stopped.contains n then continue
    let some ci := env.find? n | throwError "Unresolved incremental metadata dependency {n}"
    if let some proof ← matchingSafetyBoundary env boundary physical ci then
      stopped := stopped.insert n proof
      continue
    if boundary.rejectedRuntimeKeys.contains (safeNameKey n) then
      throwError "Accepted rejected runtime reached current logical metadata frontier {n} raw={safeNameKey n}; no old Kernel or logical stop permitted"
    checkSafe ci
    let used := references ci
    cache.modify (·.insert n used)
    fresh := fresh.insert n
    todo := todo ++ used
  return (fresh,stopped)

private structure AreaRoleResult where
  visited : Std.HashSet Name := {}
  interfaces : Std.HashSet Name := {}
  constructors : Std.HashSet Name := {}
  producers : Std.HashSet Name := {}
  boundaries : Array Json := #[]

private def incrementalRoles (env : Environment) (boundary : AreaBoundary)
    (physical : IO.Ref (Std.HashMap Name ConstantInfo))
    (cache : IO.Ref (Std.HashMap Name (Array Name)))
    (roleOnlyReads : IO.Ref (Std.HashSet Name)) (registered producers : Array String)
    (roots : Array Name) : CommandElabM AreaRoleResult := do
  let mut result : AreaRoleResult := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if result.visited.contains n then continue
    result := {result with visited := result.visited.insert n}
    let some ci := env.find? n | throwError "Missing actual role declaration {n}"
    if registered.contains n.toString then
      result := {result with interfaces := result.interfaces.insert n}
    if producers.contains n.toString then
      result := {result with producers := result.producers.insert n}
    if let .ctorInfo d := ci then
      if registered.contains d.induct.toString then
        result := {result with constructors := result.constructors.insert n}
    if let some owner := actualOwner env n then
      let noNew := !boundary.newDependent.contains owner
      if noNew && boundary.roleOwners.contains owner &&
          !boundary.changedGeometryImports.contains owner then
        if let some accepted := boundary.exactRoles[n]? then
          let some raw ← physicalCI env physical n owner | throwError "Exact role owner physical CI absent"
          unless rawCIEqual raw ci do throwError "Exact accepted role CI differs: {n}"
          let kind : String ← jsonField accepted "kind"
          let oldOwner : String ← jsonField accepted "owner"
          unless kind == declarationKind ci && oldOwner == owner.toString do
            throwError "Exact accepted role kind/owner differs: {n}"
          let xs : Array String ← jsonField accepted "interfaces"
          let cs : Array String ← jsonField accepted "constructors"
          let ps : Array String ← jsonField accepted "producers"
          for x in xs do result := {result with interfaces := result.interfaces.insert x.toName}
          for x in cs do result := {result with constructors := result.constructors.insert x.toName}
          for x in ps do result := {result with producers := result.producers.insert x.toName}
          result := {result with boundaries := result.boundaries.push <| Json.mkObj [
            ("key",toJson (safeNameKey n)),("name",toJson n.toString),
            ("owner",toJson owner.toString),("kind",toJson "exact-accepted-role"),
            ("rawPhysicalActiveCIEqual",toJson true)]}
          continue
      if noNew && !boundary.interfaceDependent.contains owner &&
          !boundary.incompleteImports.contains owner then
        result := {result with boundaries := result.boundaries.push <| Json.mkObj [
          ("key",toJson (safeNameKey n)),("name",toJson n.toString),
          ("owner",toJson owner.toString),("kind",toJson "actual-complete-import-DAG-interface-free") ]}
        continue
    let used ← match (← cache.get)[n]? with
      | some used => Pure.pure used
      | none => do
        -- Necessary old role gap only: no repeated Kernel or safety walk.
        let used := references ci
        cache.modify (·.insert n used)
        roleOnlyReads.modify (·.insert n)
        Pure.pure used
    todo := todo ++ used
  return result

private def bodyPath (own : Std.HashSet Name) (term : Expr) (target : Name) :
    CommandElabM (Option (Array Name)) := do
  let mut todo := term.getUsedConstants.map (fun n => (n, #[n]))
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (n,path) := todo.back!
    todo := todo.pop
    if n == target then return some path
    if seen.contains n then continue
    seen := seen.insert n
    unless own.contains n do continue
    let ci ← getConstInfo n
    if let some value := ci.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants.map (fun d => (d,path.push d))
  return none

private def scopedReferencePath (env : Environment) (allowedModules : Array Name)
    (root target : Name) (valueOnly : Bool) : CommandElabM (Option (Array Name)) := do
  let mut todo : Array (Name × Array Name) := #[(root, #[root])]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (n,path) := todo.back!
    todo := todo.pop
    if n == target then return some path
    if seen.contains n then continue
    seen := seen.insert n
    unless (actualOwner env n).any allowedModules.contains do continue
    let ci ← getConstInfo n
    let used := if valueOnly then
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      else references ci
    todo := todo ++ used.map (fun next => (next,path.push next))
  return none

/-- Exact full-binder bijection extracted from the unchanged literal application.
No added/dropped argument, weakened conclusion or one-way implication is accepted. -/
private def completeLiteralPermutation (a b : ConstantInfo) : CommandElabM (Option Json) := do
  unless a.levelParams.length == b.levelParams.length do return none
  let some value := a.value? (allowOpaque := true) | return none
  let levels := a.levelParams.map Level.param
  let actualType := b.type.instantiateLevelParams b.levelParams levels
  liftTermElabM do
    let leadingLambdaCount ← lambdaTelescope value fun ys _ => Pure.pure ys.size
    -- Full original TYPE, not the number of syntactically leading lambdas.
    forallTelescope a.type fun xs _ => do
      let body := (mkAppN value xs).headBeta
      unless Expr.equal body.getAppFn (mkConst b.name levels) && body.getAppNumArgs == xs.size do
        return none
      let originalEta ← mkLambdaFVars xs body (usedOnly := false) (etaReduce := false)
      unless ← isDefEq originalEta value do return none
      let mut argumentOrder : Array Nat := #[]
      for arg in body.getAppArgs do
        let mut found : Option Nat := none
        for i in [:xs.size] do
          if Expr.equal arg xs[i]! then found := some i
        let some i := found | return none
        if argumentOrder.contains i then return none
        argumentOrder := argumentOrder.push i
      unless argumentOrder.size == xs.size do return none
      let mut binderOrder : Array Nat := #[]
      for i in [:xs.size] do
        let mut found : Option Nat := none
        for j in [:argumentOrder.size] do
          if argumentOrder[j]! == i then found := some j
        let some j := found | return none
        binderOrder := binderOrder.push j
      let equal ← forallTelescope actualType fun ys conclusion => do
        unless ys.size == xs.size do return false
        let reordered ← mkForallFVars (binderOrder.map fun i => ys[i]!) conclusion (usedOnly := false)
        unless !reordered.hasFVar do return false
        isDefEq a.type reordered
      unless equal do return none
      return some <| Json.mkObj [("literal",toJson a.name.toString),("target",toJson b.name.toString),
        ("binderCount",toJson xs.size),("originalLeadingLambdaCount",toJson leadingLambdaCount),
        ("targetToLiteralBinderOrder",toJson binderOrder),
        ("literalArgumentsInActualTargetOrder",toJson argumentOrder),
        ("allBinderDomainsAndConclusionDefEqAfterExactPermutation",toJson true),
        ("originalProofHeadIsExactTarget",toJson true),("allOriginalBindersUsedExactlyOnce",toJson true),
        ("originalValueEtaExpandedAtCompletePiTelescope",toJson true),
        ("originalValueDefEqItsFullEtaExpansion",toJson true),
        ("actualTargetUniverseArgumentsExact",toJson true),
        ("originalWholeLiteralProofKernelChecked",toJson false),
        ("universeParametersAlphaRenamed",toJson true),("singleCurrentConstFullTypeDefEqClaimed",toJson false)]

private def originalSectionLiteralData (row : Json) : CommandElabM (Expr × Expr × List Name) := do
  let context : Json ← jsonField row "literalContext"
  let ns : String ← jsonField context "namespace"
  let commands : Array String ← jsonField context "commands"
  withoutModifyingEnv <| withScope (fun scope => {scope with
      currNamespace := ns.toName, openDecls := [], varDecls := #[], varUIds := #[],
      includedVars := [], omittedVars := [], levelNames := [], isNoncomputable := true}) do
    -- These are the original ordered commands, including every multiline
    -- variable BEFORE its dependent notation. Quotation precheck stays enabled.
    let namespaces : Array String ← jsonField context "commandNamespaces"
    unless namespaces.size == commands.size do throwError "Original active command namespace count changed"
    for i in [:commands.size] do
      let text := commands[i]!
      modifyScope fun scope => {scope with currNamespace := namespaces[i]!.toName}
      let stx ← match Parser.runParserCategory (← getEnv) `command text with
        | .ok stx => pure stx
        | .error error => throwError "Original section context cannot parse: {error}"
      elabCommand stx
    modifyScope fun scope => {scope with currNamespace := ns.toName}
    let text : String ← jsonField row "originalDeclarationSource"
    let target : String ← jsonField row "target"
    let scopeName : String ← jsonField row "scope"
    let sourceRange : Json ← jsonField row "sourceRange"
    let parsed ← match Parser.runParserCategory (← getEnv) `command text with
      | .ok stx => pure stx
      | .error error =>
        throwError "Original example declaration cannot parse [scope={scopeName}, target={target}, sourceRange={sourceRange.compress}]: {error}"
    unless parsed.isOfKind ``Parser.Command.declaration do
      throwError "Original section specification is not a declaration"
    let decl := parsed[1]
    unless decl.isOfKind ``Parser.Command.example do
      throwError "Section adapter requires the exact original anonymous example"
    let (binders, expected?) := Lean.Elab.expandOptDeclSig decl[1]
    let some expected := expected? | throwError "Original example omitted its explicit type"
    let value := decl[2]
    unless value.isOfKind ``Parser.Command.declValSimple do
      throwError "Original example has no simple complete proof source"
    let proof := value[1]
    let scope ← getScope
    let levels ← Lean.Elab.Command.getLevelNames
    -- Do not elaborate the historical synthetic forall a second time: notation
    -- must refer to the same true section variables as the original example.
    runTermElabM fun sectionXs => Term.withLevelNames levels do
      Term.elabBinders binders.getArgs fun explicitXs => do
        let ty ← Term.elabType expected
        let val ← Term.elabTermEnsuringType proof (some ty)
        Term.synthesizeSyntheticMVarsNoPostponing
        let mut ty ← instantiateMVars ty
        let mut val ← instantiateMVars val
        ty ← mkForallFVars explicitXs ty (usedOnly := false)
        val ← mkLambdaFVars explicitXs val (usedOnly := false) (etaReduce := false)
        for x in sectionXs.reverse do
          let info ← x.fvarId!.getDecl
          let included := scope.includedVars.any fun n =>
            n.eraseMacroScopes == info.userName.eraseMacroScopes
          if ty.containsFVar x.fvarId! || val.containsFVar x.fvarId! || included then
            ty ← mkForallFVars #[x] ty (usedOnly := false)
            val ← mkLambdaFVars #[x] val (usedOnly := false) (etaReduce := false)
        let packed := mkApp (mkLambda `_originalSource .default ty (mkBVar 0)) val
        let packed ← instantiateMVars (← Term.levelMVarToParam packed)
        ty := packed.getAppFn.bindingDomain!
        val := packed.getAppArgs[0]!
        if ty.hasFVar || val.hasFVar || ty.hasExprMVar || val.hasExprMVar ||
            ty.hasLevelMVar || val.hasLevelMVar then
          let mut details := m!"Original section/declSig remains open; no premise or binder may be dropped. type={ty}; value={val}; typeHasFVar={ty.hasFVar}; valueHasFVar={val.hasFVar}; typeHasExprMVar={ty.hasExprMVar}; valueHasExprMVar={val.hasExprMVar}; typeHasLevelMVar={ty.hasLevelMVar}; valueHasLevelMVar={val.hasLevelMVar}"
          for info in (← getLCtx) do
            if ty.containsFVar info.fvarId || val.containsFVar info.fvarId then
              details := details ++ m!"\nfreeVariable={info.userName}; id={info.fvarId.name}; type={info.type}"
          let mvars := (← getMVars ty) ++ (← getMVars val)
          for id in mvars do
            let info ← id.getDecl
            details := details ++ m!"\nexprMetavariable={id.name}; type={info.type}"
          let levels := (Lean.collectLevelMVars (Lean.collectLevelMVars {} ty) val).result
          for id in levels do
            details := details ++ m!"\nlevelMetavariable={id.name}"
          throwError details
        unless ← isDefEq ty (← inferType val) do
          throwError "Original complete source proof does not have its complete source type"
        return (ty, val, (collectLevelParams {} ty).params.toList)

private def originalSectionLiteralType (row : Json) : CommandElabM (Expr × List Name) := do
  let (ty, _, levels) ← originalSectionLiteralData row
  return (ty, levels)

private def originalLiteralType (text : String) (row : Json) : CommandElabM (Expr × List Name) := do
  if (row.getObjValAs? Bool "sectionContextDeclSigAdapter").toOption.getD false then
    return ← originalSectionLiteralType row
  let context : Json ← jsonField row "literalContext"
  let namespaceName : String ← jsonField context "namespace"
  let commands : Array String ← jsonField context "commands"
  withoutModifyingEnv <| withScope (fun scope => {scope with currNamespace := namespaceName.toName, openDecls := []}) do
    for originalCommand in commands do
      let commandSyntax ← match Parser.runParserCategory (← getEnv) `command originalCommand with
        | .ok stx => Pure.pure stx
        | .error error => throwError "Original literal context command cannot parse: {error}"
      elabCommand commandSyntax
    let stx ← match Parser.runParserCategory (← getEnv) `term text with
      | .ok stx => Pure.pure stx
      | .error error => throwError "Original complete literal syntax cannot parse: {error}"
    let originalLevelNames ← Lean.Elab.Command.getLevelNames
    liftTermElabM <| Term.withLevelNames originalLevelNames do
      let type ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars type
      let type ← Term.levelMVarToParam type
      if type.hasFVar || type.hasExprMVar || type.hasLevelMVar then
        throwError "Original complete source context incomplete; no type lowering or weakened conclusion permitted"
      return (type, (collectLevelParams {} type).params.toList)

private def polygon15AlignedWhole (a b : ConstantInfo) (originalWitnessType : Expr) (witnessName : String) : CommandElabM Json := do
  unless a.levelParams.length == b.levelParams.length do
    throwError "Original complete whole universe arity differs"
  let levels := a.levelParams.map Level.param
  let actualType := b.type.instantiateLevelParams b.levelParams levels
  let some av := a.value? (allowOpaque := true) | throwError "Original expected whole value absent"
  let some bv := b.value? (allowOpaque := true) | throwError "Actual whole value absent"
  let av := av.instantiateLevelParams a.levelParams levels
  let bv := bv.instantiateLevelParams b.levelParams levels
  liftTermElabM do
    forallTelescope originalWitnessType fun xs conclusion => do
      unless conclusion.getAppFn.constName? == some ("Eq".toName) && conclusion.getAppNumArgs == 3 do
        throwError "Original whole witness has no final full Eq"
      let lhs := conclusion.getAppArgs[1]!
      let rhs := conclusion.getAppArgs[2]!
      unless Expr.equal lhs.getAppFn (mkConst b.name levels) &&
          Expr.equal rhs.getAppFn (mkConst a.name levels) do
        throwError "Original full witness actual/expected heads changed"
      let binderIndices (args : Array Expr) : MetaM (Array Nat) := do
        let mut found : Array Nat := #[]
        for arg in args do
          let mut current : Option Nat := none
          for i in [:xs.size] do
            if Expr.equal arg xs[i]! then current := some i
          let some i := current | throwError "Whole witness argument is not its exact original fvar"
          unless !found.contains i do throwError "Whole witness argument duplicates a binder"
          found := found.push i
        return found
      let actualOrder ← binderIndices lhs.getAppArgs
      let expectedOrder ← binderIndices rhs.getAppArgs
      unless actualOrder.size == xs.size do
        throwError "Actual whole function must consume every original witness binder exactly once"
      let mut binderOrder : Array Nat := #[]
      for i in [:xs.size] do
        let mut found : Option Nat := none
        for j in [:actualOrder.size] do
          if actualOrder[j]! == i then found := some j
        let some j := found | throwError "Actual whole argument permutation is not a full bijection"
        binderOrder := binderOrder.push j
      let mut omitted : Array Nat := #[]
      let mut binderRows : Array Json := #[]
      for i in [:xs.size] do
        let decl ← xs[i]!.fvarId!.getDecl
        let domain ← inferType xs[i]!
        let prop ← isProp domain
        binderRows := binderRows.push <| Json.mkObj [("index",toJson i),
          ("name",toJson decl.userName.toString),("info",toJson (reprStr decl.binderInfo)),
          ("domainStructuralHash64",toJson (exprFingerprint domain)),("isProposition",toJson prop)]
        if !expectedOrder.contains i then
          unless prop do throwError "Original expected definition omitted a non-proof whole parameter"
          omitted := omitted.push i
      let actualEta ← mkLambdaFVars xs lhs (usedOnly := false) (etaReduce := false)
      let expectedEta ← mkLambdaFVars xs rhs (usedOnly := false) (etaReduce := false)
      let actualExpanded ← mkLambdaFVars xs (mkAppN bv lhs.getAppArgs)
        (usedOnly := false) (etaReduce := false)
      let expectedExpanded ← mkLambdaFVars xs (mkAppN av rhs.getAppArgs)
        (usedOnly := false) (etaReduce := false)
      let actualEtaType ← inferType actualEta
      let expectedEtaType ← inferType expectedEta
      let rawActualDomains ← isDefEq actualEtaType actualType
      let actualTotalBinderCount ← forallTelescopeReducing actualType fun zs _ => pure zs.size
      -- Open only the exact argument prefix supplied by the original full Eq.
      -- A returned function's remaining Pi stays intact in conclusion below.
      let (actualDomains, actualBinderRows, residualBinderRows) ←
          forallBoundedTelescope actualType (some actualOrder.size) fun ys conclusion => do
        let mut actualBinderRows : Array Json := #[]
        unless ys.size == xs.size do
          throwError "Actual constant Pi telescope and original complete witness arity differ"
        for j in [:ys.size] do
          let decl ← ys[j]!.fvarId!.getDecl
          let domain ← inferType ys[j]!
          actualBinderRows := actualBinderRows.push <| Json.mkObj [
            ("actualIndex",toJson j),("witnessIndex",toJson actualOrder[j]!),
            ("name",toJson decl.userName.toString),("info",toJson (reprStr decl.binderInfo)),
            ("domainStructuralHash64",toJson (exprFingerprint domain))]
        let residualBinderRows ← forallTelescopeReducing conclusion fun zs _ => do
          let mut rows : Array Json := #[]
          for i in [:zs.size] do
            let decl ← zs[i]!.fvarId!.getDecl
            let domain ← inferType zs[i]!
            rows := rows.push <| Json.mkObj [
              ("residualIndex",toJson i),("actualIndex",toJson (ys.size + i)),
              ("name",toJson decl.userName.toString),("info",toJson (reprStr decl.binderInfo)),
              ("domainStructuralHash64",toJson (exprFingerprint domain))]
          return rows
        unless actualTotalBinderCount == ys.size + residualBinderRows.size do
          throwError "Actual whole total/prefix/residual Pi counts do not account for every binder"
        -- Do not pass the residual telescope body here: preserve the complete
        -- returned function Pi in the full reordered type and all comparisons.
        let reordered ← mkForallFVars (binderOrder.map fun i => ys[i]!) conclusion (usedOnly := false)
        unless !reordered.hasFVar do
          throwError "Reordered actual whole Pi left an unbound domain or conclusion"
        let _ ← inferType reordered
        let equal ← isDefEq actualEtaType reordered
        return (equal, actualBinderRows, residualBinderRows)
      let typeEqual ← isDefEq actualEtaType expectedEtaType
      let actualBody ← isDefEq actualEta actualExpanded
      let expectedBody ← isDefEq expectedEta expectedExpanded
      let valueEqual ← isDefEq actualExpanded expectedExpanded
      let witnessEqual ← isDefEq lhs rhs
      unless actualDomains && typeEqual && actualBody && expectedBody && valueEqual && witnessEqual do
        throwError "Original complete witness eta whole-function comparison differs"
      return Json.mkObj [
        ("comparisonMode",toJson "original_complete_forall_witness_eta_abstracted_whole_functions"),
        ("originalWitness",toJson witnessName),("actualHead",toJson b.name.toString),
        ("expectedHead",toJson a.name.toString),("originalWitnessBinderCount",toJson xs.size),
        ("originalWitnessBinders",toJson binderRows),("actualArgumentBinderIndices",toJson actualOrder),
        ("actualConstBinderOrderForWitness",toJson binderOrder),
        ("actualConstBinders",toJson actualBinderRows),
        ("actualConstTotalPiBinderCount",toJson actualTotalBinderCount),
        ("actualConstSuppliedPrefixBinderCount",toJson actualOrder.size),
        ("actualConstResidualPiBinderCount",toJson residualBinderRows.size),
        ("actualConstSuppliedPrefixBinderRange",toJson #[0,actualOrder.size]),
        ("actualConstResidualPiBinderRange",toJson #[actualOrder.size,actualTotalBinderCount]),
        ("actualConstResidualPiBinders",toJson residualBinderRows),
        ("actualConstTotalPrefixResidualCountsExact",toJson true),
        ("completeResidualFunctionPiRetainedInTypeAndWholeValueComparisons",toJson true),
        ("actualArgumentMappingIsFullExactFVarBijection",toJson true),
        ("actualConstTypeComparedAfterExactWholeBinderPermutation",toJson true),
        ("actualEtaTypeDefEqRawActualType",toJson rawActualDomains),
        ("actualConstTypeNoDomainsDropped",toJson true),
        ("expectedArgumentBinderIndices",toJson expectedOrder),("expectedOmittedProofBinderIndices",toJson omitted),
        ("expectedOmittedBindersAreOnlyOriginalPropositions",toJson true),
        ("everyOriginalForallBinderRetainedOnBothWholeFunctions",toJson true),
        ("exactOriginalHeadsAndAllApplicationArgumentsVerified",toJson true),
        ("allOriginalActualDomainsAndConclusionDefEq",toJson actualDomains),
        ("alignedCompleteTypeDefEq",toJson typeEqual),("alignedWholeValueDefEq",toJson valueEqual),
        ("actualExpandedWholeBodyDefEq",toJson actualBody),("expectedExpandedWholeBodyDefEq",toJson expectedBody),
        ("wholeOriginalEqualityExprDefEq",toJson witnessEqual),
        ("alignedActualWholeTypeStructuralHash64",toJson (exprFingerprint actualEtaType)),
        ("alignedExpectedWholeTypeStructuralHash64",toJson (exprFingerprint expectedEtaType)),
        ("expectedDefinitionOrWitnessChanged",toJson false),("rawConstTypeDefEqClaimed",toJson false),
        ("additionalExpectedCIOrKernelChecksInvented",toJson false)]


private def polygon15WholeEquation (row : Json) : CommandElabM Expr := do
  let witness : Option String ← jsonField row "witness"
  if let some name := witness then
    let w ← getConstInfo name.toName
    let literalOwner : String ← jsonField row "literalOwner"
    unless actualOwner ((← getEnv).setExporting false) w.name == some literalOwner.toName do
      throwError "Original whole witness owner changed"
    return w.type
  let text : String ← jsonField row "sourceFullEqualityLiteral"
  let (source, _) ← originalLiteralType text row
  if (row.getObjValAs? Bool "sectionContextDeclSigAdapter").toOption.getD false then
    -- This source already has the original used section variables and ALL
    -- explicit example binders. Do not run usedOnly again on explicit binders.
    return source
  -- Original section variables are supplied literally; retain exactly those
  -- used by the independently elaborated Eq, as Lean generalizes an example.
  liftTermElabM <| forallTelescope source fun xs conclusion =>
    mkForallFVars xs conclusion (usedOnly := true)

/- Shared source-anchor family path. The imported whole Checks remain authority. -/
private def checkOriginalSourceAnchor (row : Json) : CommandElabM Unit := do
  let anchor : Json ← jsonField row "sourceAnchor"
  let source : Json ← jsonField anchor "source"
  let path : String ← jsonField source "path"
  let startByte : Nat ← jsonField anchor "startByte"
  let endByte : Nat ← jsonField anchor "endByteExclusive"
  let bytes ← IO.FS.readBinFile path
  unless startByte < endByte && endByte ≤ bytes.size do
    throwError "Original source anchor is outside its exact complete Checks"
  let some actual := String.fromUTF8? (bytes.extract startByte endByte)
    | throwError "Original source block is not UTF8"
  let expected : String ← jsonField row "originalDeclarationSource"
  unless actual == expected do throwError "Original full declaration/proof bytes changed"
  let context : Json ← jsonField row "literalContext"
  let originalPrefix : Json ← jsonField context "originalPrefixReference"
  unless (← jsonField originalPrefix "endByteExclusive" : Nat) == startByte do
    throwError "Full original prefix/section boundary changed"

private def originalSourceData (env : Environment) (row : Json) :
    CommandElabM (Expr × Expr × List Name) := do
  checkOriginalSourceAnchor row
  let literal : Option String ← jsonField row "namedLiteral"
  if let some name := literal then
    let n := name.toName
    let owner : String ← jsonField row "literalOwner"
    unless actualOwner env n == some owner.toName do
      throwError "Original named check is not owned by its exact complete Checks module"
    let ci ← getConstInfo n
    let some value := ci.value? (allowOpaque := true)
      | throwError "Original named complete type/value/proof unavailable"
    checkSafe ci
    liftTermElabM do
      unless ← isDefEq ci.type (← inferType value) do
        throwError "Original named proof/value lost its entire compiler-generalized Pi"
    return (ci.type, value, ci.levelParams)
  else
    -- Official example parser/section closure, including independent universes,
    -- include/omit and every explicit binder. Never generate an anonymous CI.
    originalSectionLiteralData row

private def originalSourceWhole (ty proof : Expr) (row : Json) : CommandElabM Json := do
  let requireDefEq : Bool ← jsonField row "requireMetaDefEq"
  let wholeGroup : Bool ← jsonField row "wholeConstructionGroup"
  liftTermElabM do
    unless ← isDefEq (← inferType proof) ty do
      throwError "Original full typed proof changed"
    forallTelescope ty fun xs conclusion => do
      let conclusion ← whnf conclusion
      let eq := conclusion.getAppFn.constName? == some ``Eq && conclusion.getAppNumArgs == 3
      let heq := conclusion.getAppFn.constName? == some ``HEq && conclusion.getAppNumArgs == 4
      if !wholeGroup || (!eq && !heq) then
        return Json.mkObj [("isEquation",toJson (eq || heq)),
          ("wholeConstructionGroup",toJson wholeGroup),
          ("fullOriginalTypedStatementAndValueChecked",toJson true),
          ("allOriginalPiBindersRetained",toJson true),
          ("completeOriginalTelescopeBinderCount",toJson xs.size),
          ("nonEquationWholeGroupNotMisreportedAsEq",toJson (wholeGroup && !eq && !heq))]
      let lhs := conclusion.getAppArgs[1]!
      let rhs := if eq then conclusion.getAppArgs[2]! else conclusion.getAppArgs[3]!
      if heq then
        unless ← isDefEq conclusion.getAppArgs[0]! conclusion.getAppArgs[2]! do
          throwError "Whole original HEq operand types differ"
      let left ← mkLambdaFVars xs lhs (usedOnly := false) (etaReduce := false)
      let right ← mkLambdaFVars xs rhs (usedOnly := false) (etaReduce := false)
      let types ← isDefEq (← inferType left) (← inferType right)
      let values ← isDefEq left right
      let sides ← isDefEq lhs rhs
      unless types do throwError "Whole original function types differ"
      let rebuilt ← mkForallFVars xs conclusion (usedOnly := false)
      unless ← isDefEq ty rebuilt do throwError "Whole original Pi equation was lowered"
      let sourceProofType ← isDefEq (← inferType proof) ty
      let mut wholeProofType := false
      if requireDefEq then
        unless types && values && sides do
          throwError "Original literal-rfl whole equation is not DefEq"
      else if eq then
        let mut wholeProof := mkAppN proof xs
        unless ← isDefEq (← inferType wholeProof) conclusion do
          throwError "Original proof application lost complete residual Eq"
        for x in xs.reverse do
          wholeProof ← mkLambdaFVars #[x] wholeProof (usedOnly := false) (etaReduce := false)
          wholeProof ← mkAppM ``funext #[wholeProof]
        wholeProof ← instantiateMVars wholeProof
        if wholeProof.hasFVar || wholeProof.hasExprMVar || wholeProof.hasLevelMVar then
          throwError "Source-anchored whole function proof remains open"
        wholeProofType ← isDefEq (← inferType wholeProof) (← mkEq left right)
        unless wholeProofType do throwError "Source proof does not prove full whole-lambda Eq"
      else
        -- A non-DefEq HEq requires a dedicated whole-function transport. Do not
        -- silently count only its pointwise source proof as that transport.
        throwError "Unsupported proved non-DefEq HEq whole-function transport"
      return Json.mkObj [("isEquation",toJson true),("wholeConstructionGroup",toJson true),
        ("originalEquationConstructor",toJson (if eq then "Eq" else "HEq")),
        ("requireMetaDefEq",toJson requireDefEq),
        ("rawWholeFunctionTypesDefEq",toJson types),("rawWholeFunctionValuesDefEq",toJson values),
        ("rawEquationSidesDefEq",toJson sides),
        ("entireOriginalForallEquationVerified",toJson true),
        ("originalClosedProofHasExactFullPiEquationType",toJson sourceProofType),
        ("originalProofEstablishesEntireWholeLambdaEquation",toJson wholeProofType),
        ("originalProofRoute",toJson (if requireDefEq then "original_DefEq_equation"
          else "original_proved_complete_function_Eq")),
        ("completeOriginalTelescopeBinderCount",toJson xs.size),
        ("allOriginalPiBindersRetained",toJson true)]

private def completeOriginalSourceFamily (env : Environment) (contract : Json)
    (output : System.FilePath) : CommandElabM Json := do
  let specs : Array Json ← jsonField contract "sourceChecks"
  let modules : Array String ← jsonField contract "newModules"
  let mut rows : Array Json := #[]
  let mut targets : Std.HashMap String String := {}
  for row in specs do
    let (ty, value, _) ← originalSourceData env row
    if ty.hasSorry || value.hasSorry then throwError "Admission in original source type/value"
    let whole ← originalSourceWhole ty value row
    let mut refs : Array Json := #[]
    for n in ty.getUsedConstants ++ value.getUsedConstants do
      if let some owner := actualOwner env n then
        if modules.contains owner.toString then
          targets := targets.insert n.toString owner.toString
          refs := refs.push <| Json.mkObj [("name",toJson n.toString),("owner",toJson owner.toString)]
    rows := rows.push <| Json.mkObj [("sourceId",(← jsonField row "sourceId" : Json)),
      ("scope",(← jsonField row "scope" : Json)),("sourceRange",(← jsonField row "sourceRange" : Json)),
      ("namedLiteral",(← jsonField row "namedLiteral" : Json)),
      ("fullClosedTypeStructuralHash64",toJson (exprFingerprint ty)),
      ("fullTypedProofValueElaborated",toJson true),("whole",whole),
      ("actualCurrentMathematicalReferences",toJson refs),
      ("anonymousImportedCIInvented",toJson false)]
  unless rows.size == specs.size do throwError "Original source family coverage incomplete"
  let result := Json.mkObj [("status",toJson "passed_source_anchor_family_before_owned_kernel"),
    ("sourceChecks",toJson rows),("sourceCounts",(← jsonField contract "sourceCounts" : Json)),
    ("actualSourceExpressionRoleTargets",toJson (targets.toList.toArray.map fun (name,owner) =>
      Json.mkObj [("target",toJson name),("canonicalModule",toJson owner)])),
    ("fullOriginalTypesValuesProofsAndAllPiRetained",toJson true),
    ("allOriginalCompleteChecksCompiledSeparatelyRequired",toJson true),
    ("ownedKernelChecksExecuted",toJson (0 : Nat)),("jointProductionAccepted",toJson false)]
  IO.FS.writeFile output result.pretty
  return result

private def polygon15OriginalEquationCheck (row : Json) : CommandElabM Json := do
  let target : String ← jsonField row "target"
  let scopeName : String ← jsonField row "scope"
  let sourceRange : Json ← jsonField row "sourceRange"
  let originalSource : String ← jsonField row "originalDeclarationSource"
  let requireDefEq : Bool ← jsonField row "requireMetaDefEq"
  let shape : String ← jsonField row "originalEquationConstructor"
  if !requireDefEq then
    checkOriginalSourceAnchor row
    let proofContract : Json ← jsonField row "originalProvedWholeEquality"
    unless (← jsonField proofContract "originalFullDeclarationSource" : String) == originalSource &&
        (← jsonField proofContract "proofRoute" : String) == "original_proved_complete_function_Eq" &&
        (← jsonField proofContract "sourceAnchor" : Json) == (← jsonField row "sourceAnchor" : Json) do
      throwError "Source-anchored original proved whole declaration/proof changed"
  let (wt, proofValue?) ← if requireDefEq then do
    let wt ← polygon15WholeEquation row
    pure (wt, none)
  else do
    let (ty, value, _) ← originalSectionLiteralData row
    pure (ty, some value)
  let (verified, rawTypes, rawValues, rawEquation, sourceProofType, wholeProofType, binderCount) ←
      liftTermElabM <| forallTelescope wt fun xs conclusion => do
        let lhs ← if shape == "Eq" then
          unless conclusion.getAppFn.constName? == some ``Eq && conclusion.getAppNumArgs == 3 do
            throwError "Original complete final Eq changed"
          pure conclusion.getAppArgs[1]!
        else if shape == "HEq" then
          unless conclusion.getAppFn.constName? == some ``HEq && conclusion.getAppNumArgs == 4 do
            throwError "Original complete final HEq changed"
          unless ← isDefEq conclusion.getAppArgs[0]! conclusion.getAppArgs[2]! do
            throwError "Original HEq complete operand types differ"
          pure conclusion.getAppArgs[1]!
        else throwError "Unsupported original equation constructor"
        let rhs := if shape == "Eq" then conclusion.getAppArgs[2]! else conclusion.getAppArgs[3]!
        unless lhs.getUsedConstants.contains target.toName do
          throwError "Original whole target association changed [scope={scopeName}, target={target}, range={sourceRange.compress}, source={originalSource}, lhs={lhs}, rhs={rhs}]"
        let left ← mkLambdaFVars xs lhs (usedOnly := false) (etaReduce := false)
        let right ← mkLambdaFVars xs rhs (usedOnly := false) (etaReduce := false)
        let types ← isDefEq (← inferType left) (← inferType right)
        let values ← isDefEq left right
        let equation ← isDefEq lhs rhs
        let rebuilt ← mkForallFVars xs conclusion (usedOnly := false)
        unless ← isDefEq wt rebuilt do throwError "Full original Pi equation changed"
        if requireDefEq then
          return (types && values && equation, types, values, equation, false, false, xs.size)
        let some originalProof := proofValue? | throwError "Original complete proof absent"
        let sourceProofType ← isDefEq (← inferType originalProof) wt
        unless sourceProofType do throwError "Original proof lost its exact complete Pi Eq type"
        let mut wholeProof := mkAppN originalProof xs
        unless ← isDefEq (← inferType wholeProof) conclusion do
          throwError "Original proof application lost the full residual Eq"
        for x in xs.reverse do
          wholeProof ← mkLambdaFVars #[x] wholeProof (usedOnly := false) (etaReduce := false)
          wholeProof ← mkAppM ``funext #[wholeProof]
        wholeProof ← instantiateMVars wholeProof
        if wholeProof.hasFVar || wholeProof.hasExprMVar || wholeProof.hasLevelMVar then
          throwError "Derived original whole-function Eq proof remains open"
        let wholeEq ← mkEq left right
        let wholeProofType ← isDefEq (← inferType wholeProof) wholeEq
        unless wholeProofType do throwError "Original proof does not establish entire whole-lambda Eq"
        return (types && sourceProofType && wholeProofType, types, values, equation,
          sourceProofType, wholeProofType, xs.size)
  return Json.mkObj [("originalEquationConstructor",toJson shape),("target",toJson target),
    ("kind",(← jsonField row "kind" : Json)),("sourceRange",sourceRange),
    ("scope",toJson scopeName),("requireMetaDefEq",toJson requireDefEq),
    ("rawWholeFunctionTypesDefEq",toJson rawTypes),
    ("rawWholeFunctionValuesDefEq",toJson rawValues),
    ("rawEquationSidesDefEq",toJson rawEquation),
    ("entireOriginalForallEquationDefEq",toJson (rawTypes && rawValues && rawEquation)),
    ("entireOriginalForallEquationVerified",toJson verified),
    ("originalClosedProofHasExactFullPiEquationType",toJson sourceProofType),
    ("originalProofEstablishesEntireWholeLambdaEquation",toJson wholeProofType),
    ("originalProofRoute",toJson (if requireDefEq then "original_DefEq_equation"
      else "original_proved_complete_function_Eq")),
    ("completeOriginalTelescopeBinderCount",toJson binderCount),
    ("derivedWholeProofKernelChecked",toJson false),
    ("allOriginalEquationBindersAndDomainsRetained",toJson true),
    ("anonymousProofCertifiedByOriginalCompleteChecksCompilation",toJson true),
    ("expectedConstantInvented",toJson false),("additionalLiteralKernelChecksInvented",toJson false)]

private def completeFamily (env : Environment) (contract : Json) (output : System.FilePath)
    (expectedBatch : String) (expectedSourceCount expectedSourceLines : Nat) : CommandElabM Json := do
  if ← output.pathExists then throwError "Preserve earlier family checkpoint"
  unless (← jsonField contract "batch" : String) == expectedBatch do
    throwError "Fixed mathematical scope changed"
  unless (← jsonField contract "sourceCount" : Nat) == expectedSourceCount &&
      (← jsonField contract "sourceLines" : Nat) == expectedSourceLines do throwError "Fixed source count/lines changed"
  if (contract.getObjValAs? String "schema").toOption == some "source-anchor-elaborated-family-v2" then
    return ← completeOriginalSourceFamily env contract output
  let named : Array Json ← jsonField contract "familySpecifications"
  let anonymous : Array Json ← jsonField contract "anonymousFullTypeSpecifications"
  let whole : Array Json ← jsonField contract "independentWholeValues"
  let parent : Array Json ← jsonField contract "parentWholeValueSpecifications"
  let normalization : Array Json ← jsonField contract "additionalNormalizationSpecifications"
  let extraTypes : Array Json ← jsonField contract "additionalParentTypeSpecifications"
  let anonymousWhole : Array Json ← jsonField contract "anonymousWholeValueSpecifications"
  let expressionWhole : Array Json ← jsonField contract "namedWholeExpressionSpecifications"
  let fieldEquations : Array Json ← jsonField contract "additionalExactDataFieldSpecifications"
  let partitions : Json ← jsonField contract "fixedFamilyPartition"
  unless named.size == (← jsonField partitions "catalogNamedTypes" : Nat) &&
      anonymous.size == (← jsonField partitions "catalogAnonymousTypes" : Nat) &&
      extraTypes.size == (← jsonField partitions "additionalParentTypes" : Nat) &&
      whole.size == (← jsonField partitions "strongNamedNewWhole" : Nat) &&
      parent.size == (← jsonField partitions "namedParentWhole" : Nat) &&
      anonymousWhole.size == (← jsonField partitions "anonymousWhole" : Nat) &&
      expressionWhole.size == (← jsonField partitions "namedExpressionWhole" : Nat) &&
      fieldEquations.size == (← jsonField partitions "additionalExactDataFields" : Nat) &&
      normalization.size == (← jsonField partitions "additionalNormalizations" : Nat) do
    throwError "Original source specification partitions changed"
  let mut direct : Array Json := #[]
  let mut permutations : Array Json := #[]
  let mut anonymousTypes : Array Json := #[]
  let mut values : Array Json := #[]
  let mut parentValues : Array Json := #[]
  let mut normalizations : Array Json := #[]
  let mut failures : Array Json := #[]
  for row in named ++ extraTypes do
    let literal : String ← jsonField row "literal"
    let target : String ← jsonField row "target"
    let owner : String ← jsonField row "canonicalModule"
    let literalOwner : String ← jsonField row "literalOwner"
    let a ← getConstInfo literal.toName
    let b ← getConstInfo target.toName
    unless actualOwner env a.name == some literalOwner.toName &&
        actualOwner env b.name == some owner.toName do throwError "Original named literal owner changed"
    let equal ← if a.levelParams.length == b.levelParams.length then
      liftTermElabM <| isDefEq a.type (b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param))
      else Pure.pure false
    let result := Json.mkObj [("literal",toJson literal),("target",toJson target),
      ("isDefEq",toJson equal),("universeParametersAlphaRenamed",toJson true)]
    if equal then direct := direct.push result
    else
      match ← completeLiteralPermutation a b with
      | some exact => permutations := permutations.push exact
      | none => failures := failures.push result
  for row in anonymous do
    let target : String ← jsonField row "target"
    let owner : String ← jsonField row "canonicalModule"
    let text : String ← jsonField row "sourceFullPiLiteral"
    let (expected, levels) ← originalLiteralType text row
    let b ← getConstInfo target.toName
    unless actualOwner env b.name == some owner.toName do throwError "Original anonymous target owner changed"
    let equal ← if levels.length == b.levelParams.length then
      liftTermElabM <| isDefEq expected (b.type.instantiateLevelParams b.levelParams (levels.map Level.param))
      else Pure.pure false
    let result := Json.mkObj [("target",toJson target),("isDefEq",toJson equal),
      ("actualLevelParameters",toJson (b.levelParams.map Name.toString)),
      ("independentlyGeneralizedSourceLevelParameters",toJson (levels.map Name.toString)),
      ("entireOriginalPiTypeElaborated",toJson true),("originalNamespaceOpenOptionsRetained",toJson true),
      ("sourceTypeStarNotInstantiatedAtTypeZero",toJson true),
      ("sourceRange",(← jsonField row "sourceRange" : Json)),
      ("anonymousProofCertifiedByOriginalCompleteChecksCompilation",toJson true),
      ("importedExampleCIClaimed",toJson false),("expectedConstantInvented",toJson false)]
    if !equal then failures := failures.push result
    anonymousTypes := anonymousTypes.push result
  for row in whole do
    let literal : String ← jsonField row "expected"
    let target : String ← jsonField row "target"
    let owner : String ← jsonField row "canonicalModule"
    let literalOwner : String ← jsonField row "literalOwner"
    let a ← getConstInfo literal.toName
    let b ← getConstInfo target.toName
    unless actualOwner env a.name == some literalOwner.toName &&
        actualOwner env b.name == some owner.toName do throwError "Original whole source triple owner changed"
    let wt ← polygon15WholeEquation row
    let witness : Option String ← jsonField row "witness"
    let some av := a.value? (allowOpaque := true) | throwError "Original independent whole body absent"
    let some bv := b.value? (allowOpaque := true) | throwError "Actual original whole body absent"
    let rawType ← if a.levelParams.length == b.levelParams.length then
      liftTermElabM <| isDefEq a.type (b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param))
      else Pure.pure false
    let rawValue ← if a.levelParams.length == b.levelParams.length then
      liftTermElabM <| isDefEq av (bv.instantiateLevelParams b.levelParams (a.levelParams.map Level.param))
      else Pure.pure false
    -- Every exact frozen source triple uses this strong original full-Eq route;
    -- raw observations remain observations, never a general fallback license.
    let aligned ← polygon15AlignedWhole a b wt (witness.getD "original-anonymous-rfl-Eq-no-imported-CI")
    values := values.push <| Json.mkObj [("target",toJson target),("literal",toJson literal),
      ("originalEqualityWitness",toJson witness),("sourceRange",(← jsonField row "sourceRange" : Json)),
      ("rawConstTypeDefEq",toJson rawType),("rawConstValueDefEq",toJson rawValue),
      ("originalWholeWitnessFunctionAlignment",aligned),
      ("expectedCIIsOriginalNotGenerated",toJson true),("additionalLiteralKernelChecksInvented",toJson false)]
  for row in parent do
    let result ← polygon15OriginalEquationCheck row
    unless (← jsonField result "entireOriginalForallEquationVerified" : Bool) do failures := failures.push result
    parentValues := parentValues.push result
  for row in normalization do
    let result ← polygon15OriginalEquationCheck row
    unless (← jsonField result "entireOriginalForallEquationVerified" : Bool) do failures := failures.push result
    normalizations := normalizations.push result
  let mut anonymousWholeResults : Array Json := #[]
  let mut expressionWholeResults : Array Json := #[]
  let mut fieldResults : Array Json := #[]
  for row in anonymousWhole do
    let result ← polygon15OriginalEquationCheck row
    unless (← jsonField result "entireOriginalForallEquationVerified" : Bool) do failures := failures.push result
    anonymousWholeResults := anonymousWholeResults.push result
  for row in expressionWhole do
    let result ← polygon15OriginalEquationCheck row
    unless (← jsonField result "entireOriginalForallEquationVerified" : Bool) do failures := failures.push result
    expressionWholeResults := expressionWholeResults.push result
  for row in fieldEquations do
    let result ← polygon15OriginalEquationCheck row
    unless (← jsonField result "entireOriginalForallEquationVerified" : Bool) do failures := failures.push result
    fieldResults := fieldResults.push result
  let passed := failures.isEmpty && direct.size + permutations.size == named.size + extraTypes.size &&
    anonymousTypes.size == anonymous.size && values.size == whole.size && parentValues.size == parent.size &&
    normalizations.size == normalization.size && anonymousWholeResults.size == anonymousWhole.size &&
    expressionWholeResults.size == expressionWhole.size && fieldResults.size == fieldEquations.size
  let result := Json.mkObj [("status",toJson (if passed then "passed_complete_family_signatures_before_owned_kernel"
      else "failed_complete_family_signatures_before_owned_kernel")),
    ("originalFixedTypes",toJson direct),("exactWholeBinderPermutations",toJson permutations),
    ("anonymousCompleteTypeChecks",toJson anonymousTypes),("originalWholeValues",toJson values),
    ("parentWholeEqualityChecks",toJson parentValues),("additionalNormalizationChecks",toJson normalizations),
    ("anonymousWholeEqualityChecks",toJson anonymousWholeResults),
    ("namedWholeExpressionChecks",toJson expressionWholeResults),("additionalExactDataFieldChecks",toJson fieldResults),
    ("additionalParentTypeSpecifications",toJson extraTypes),
    ("completeOriginalTypeSpecifications",toJson (named.size + anonymous.size)),
    ("additionalOriginalParentTypeSpecifications",toJson extraTypes.size),
    ("strongNamedNewWholeComparisons",toJson values.size),
    ("originalWholeEquationOccurrences",toJson (whole.size + parent.size + expressionWhole.size + anonymousWhole.size)),
    ("failures",toJson failures),("ownedKernelChecksExecuted",toJson (0 : Nat)),
    ("fullOwnedInventoryExecuted",toJson false),("jointProductionAccepted",toJson false),
    ("anonymousExampleImportedCINamesInvented",toJson false)]
  IO.FS.writeFile output result.pretty
  unless passed do throwError "Complete original family differs before owned/Kernel; diagnostic saved"
  return result

private def constructionPaths (env : Environment) (contract : Json) : CommandElabM (Array Json) := do
  let rows : Array Json ← jsonField contract "actualInterfaceConstructionContracts"
  let mut result : Array Json := #[]
  for row in rows do
    let root : String ← jsonField row "producer"
    let target : String ← jsonField row "constructor"
    let scope : Array String ← jsonField row "scopeModules"
    let .ctorInfo ctor ← getConstInfo target.toName | throwError "Source construction endpoint is not actual ctor"
    let some path ← scopedReferencePath env (scope.map String.toName) root.toName target.toName true
      | throwError "Actual value-only interface construction path missing {root} {target}"
    let fields := (row.getObjValAs? (Array String) "sourceFields").toOption.getD #[]
    if !fields.isEmpty then
      unless ctor.numFields == fields.size do throwError "Actual source-indexed constructor field count changed"
      for field in fields do
        let _ ← getConstInfo (ctor.induct ++ field.toName)
    result := result.push <| Json.mkObj [("producer",toJson root),("constructor",toJson target),
      ("scopeModules",toJson scope),("actualValueOnlyBodyPath",toJson (path.map Name.toString)),
      ("sourceFields",toJson fields),("actualConstructorFieldCount",toJson ctor.numFields),
      ("metadataPathIsNotConstruction",toJson true),("sameOriginalFullTypeAndWholeValueContractsRetained",toJson true)]
  return result

private def currentRoles (env : Environment) (boundary : AreaBoundary)
    (physical : IO.Ref (Std.HashMap Name ConstantInfo))
    (cache : IO.Ref (Std.HashMap Name (Array Name)))
    (roleReads : IO.Ref (Std.HashSet Name)) (contract vocabulary : Json)
    (policy : Option Json) : CommandElabM (Array Json × Array Json × Nat) := do
  let registered : Array String ← jsonField vocabulary "registeredInterfaces"
  let producerNames : Array String ← jsonField vocabulary "producerNames"
  let allPaper : Array String ← jsonField vocabulary "allPaperNames"
  let normalOuter : Array String ← jsonField vocabulary "sourcePermittedNormalExplicitInterfaces"
  let targets : Array Json ← jsonField contract "roleTargets"
  let extras := allPaper.filter fun n => !registered.contains n
  let noCertificates := {boundary with exactRoles := {}}
  let mut rows : Array Json := #[]
  let mut diagnostics : Array Json := #[]
  let mut failures := 0
  let scanOuter (ci : ConstantInfo) : CommandElabM (Array Name × Array Json) := liftTermElabM do
    forallTelescopeReducing ci.type fun inputs _ => do
      let mut domains : Array Name := #[]
      let mut binders : Array Json := #[]
      for x in inputs do
        let d ← x.fvarId!.getDecl
        let ty ← inferType x
        domains := domains ++ ty.getUsedConstants
        binders := binders.push <| Json.mkObj [("name",toJson d.userName.toString),
          ("info",toJson (reprStr d.binderInfo)),("typeStructuralHash64",toJson (exprFingerprint ty)),
          ("directRegisteredInterface",toJson (ty.getAppFn.constName?.filter
            (fun n => allPaper.contains n.toString) |>.map Name.toString))]
      return (domains,binders)
  let bounded (actual : Std.HashSet Name) (required allowed : Array String) : Bool :=
    required.all (fun n => actual.contains n.toName) && actual.toArray.all (fun n => allowed.contains n.toString)
  for source in targets do
    let name : String ← jsonField source "target"
    let owner : String ← jsonField source "canonicalModule"
    let n := name.toName
    let ci ← getConstInfo n
    unless actualOwner env n == some owner.toName do throwError "Role claim owner changed {name}"
    let (domains,binders) ← scanOuter ci
    let explicit := binders.filterMap fun row => (row.getObjValAs? String "directRegisteredInterface").toOption
    let body ← incrementalRoles env boundary physical cache roleReads registered producerNames #[n]
    let outer ← incrementalRoles env boundary physical cache roleReads registered producerNames domains
    let extraBody ← incrementalRoles env noCertificates physical cache roleReads extras #[] #[n]
    let extraOuter ← incrementalRoles env noCertificates physical cache roleReads extras #[] domains
    let mut normalForClaim := normalOuter
    let mut noWanted := explicit.all normalForClaim.contains
    let noExtra := extraBody.interfaces.isEmpty && extraOuter.interfaces.isEmpty
    let mut requiredAndAllowed := Json.null
    let mut roleBounds := false
    if let some p := policy then
      let expected : Json ← jsonField p "perClaimExpectedRoles"
      let want ← match expected.getObjVal? name with
        | .ok value => Pure.pure value
        | .error _ => throwError "No explicit current per-claim policy {name}"
      requiredAndAllowed := want
      let requiredOuter : Array String ← jsonField want "outer"
      normalForClaim ← jsonField want "normalOuter"
      noWanted := explicit == normalForClaim && normalForClaim == requiredOuter
      let raw : Array String ← jsonField want "rawOuter"
      let rawAllowed : Array String ← jsonField want "rawOuterAllowed"
      let required : Array String ← jsonField want "body"
      let allowed : Array String ← jsonField want "allowedBody"
      let ctors : Array String ← jsonField want "constructor"
      let allowedCtors : Array String ← jsonField want "allowedConstructor"
      let producers : Array String ← jsonField want "producer"
      let allowedProducers : Array String ← jsonField want "allowedProducer"
      roleBounds := explicit.size == requiredOuter.size && requiredOuter.all explicit.contains &&
        bounded outer.interfaces raw rawAllowed && bounded body.interfaces required allowed &&
        bounded body.constructors ctors allowedCtors && bounded body.producers producers allowedProducers
    let passed := noWanted && noExtra && roleBounds
    if !passed then failures := failures + 1
    let actual := Json.mkObj [("outer",toJson explicit),
      ("rawOuter",toJson (outer.interfaces.toArray.map Name.toString)),
      ("body",toJson (body.interfaces.toArray.map Name.toString)),
      ("constructor",toJson (body.constructors.toArray.map Name.toString)),
      ("producer",toJson (body.producers.toArray.map Name.toString)),
      ("extras",toJson (extraBody.interfaces.toArray.map Name.toString)),
      ("extraDomains",toJson (extraOuter.interfaces.toArray.map Name.toString))]
    diagnostics := diagnostics.push <| Json.mkObj [("name",toJson name),("pass",toJson passed),
      ("checks",Json.mkObj [("noWantedOuter",toJson noWanted),("noExtraPaper",toJson noExtra),
        ("explicitAndTransitivePerClaimBounds",toJson roleBounds)]),
      ("requiredAndAllowed",requiredAndAllowed),("actual",actual)]
    let mut ctorRows : Array Json := #[]
    for ctor in body.constructors.toArray do
      let .ctorInfo info ← getConstInfo ctor | throwError "Reported constructor is not ctor"
      ctorRows := ctorRows.push <| Json.mkObj [("name",toJson ctor.toString),("interface",toJson info.induct.toString)]
    rows := rows.push <| Json.mkObj [("name",toJson name),("actualOwner",toJson owner),
      ("typeStructuralHash64",toJson (exprFingerprint ci.type)),("outerBinders",toJson binders),
      ("outerDomainInterfaces",toJson explicit),("rawOuterTypeDependencyInterfaces",toJson (outer.interfaces.toArray.map Name.toString)),
      ("bodyRegisteredInterfaces",toJson (body.interfaces.toArray.map Name.toString)),
      ("bodyInterfaceConstructors",toJson ctorRows),("usedProvedImplementations",toJson (body.producers.toArray.map Name.toString)),
      ("normalOuterInterfaces",toJson normalForClaim),
      ("unimplementedOuterPaperPremises",toJson (explicit.filter fun n => !normalForClaim.contains n)),
      ("unresolvedExtraPaperInterfaces",toJson (extraBody.interfaces.toArray.map Name.toString)),
      ("unresolvedOuterPaperInterfaces",toJson (extraOuter.interfaces.toArray.map Name.toString)),
      ("sourceRequiredMinimaAndCurrentTransitiveCensusSeparated",toJson true),
      ("metadataConstructorsAreNotValueConstruction",toJson true),("currentRolePolicyBoundsChecked",toJson roleBounds),
      ("currentOwnedRoleCITypeAndAvailableValueKernelChecked",toJson policy.isSome),
      ("oldFullRoleClosureReplayed",toJson false)]
  return (rows,diagnostics,failures)

/-- Source prototype only; production adoption and binding are intentionally absent. -/
structure Stage2IntegrationSpec where
  batch : String
  sourceCount : Nat
  sourceLines : Nat
  contractsPath : String
  output : String
  vocabularyPath : String
  boundaryPolicyPath : String
  rolePolicyPath : Option String := none
  census : Bool := false
  collectThenClassify : Bool := false

def stage2IntegrationCollect (spec : Stage2IntegrationSpec) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let contractsPath := spec.contractsPath
  let contract ← readJson contractsPath
  let output := spec.output
  if ← (System.FilePath.mk output).pathExists then throwError "Preserve earlier result"
  let familyOutput := (System.FilePath.mk output).withFileName "family-signatures.json"
  let family ← completeFamily env contract familyOutput spec.batch spec.sourceCount spec.sourceLines
  let contract ← if (contract.getObjValAs? String "schema").toOption == some "source-anchor-elaborated-family-v2" then do
    let targets : Json ← jsonField family "actualSourceExpressionRoleTargets"
    pure (contract.setObjVal! "roleTargets" targets)
  else pure contract
  let interfaceConstructions ← constructionPaths env contract
  let moduleStrings : Array String ← jsonField contract "newModules"
  let toolRows : Array Json ← jsonField contract "wholeLiteralModules"
  let toolStrings ← toolRows.mapM fun row => (jsonField row "canonicalModule" : CommandElabM String)
  let modules := moduleStrings.map String.toName
  let inventoryModules := modules ++ toolStrings.map String.toName
  let vocabularyPath := spec.vocabularyPath
  let vocabulary ← readJson vocabularyPath
  let boundaryPath := spec.boundaryPolicyPath
  let runtimePolicy ← readJson boundaryPath
  let boundary ← loadBoundary env modules (← jsonField vocabulary "allPaperNames") runtimePolicy
  let physical ← IO.mkRef ({} : Std.HashMap Name ConstantInfo)
  let cache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let roleOnlyReads ← IO.mkRef ({} : Std.HashSet Name)
  let census := spec.census
  if census then
    let (roles,diagnostics,_) ← currentRoles env boundary physical cache roleOnlyReads contract vocabulary none
    IO.FS.writeFile output (Json.mkObj [("status",toJson "actual_role_census_only_not_joint_production"),
      ("roles",toJson roles),("targets",toJson diagnostics),("actualInterfaceConstructionUses",toJson interfaceConstructions),
      ("familySignatures",family),("ownedKernelChecksExecuted",toJson (0 : Nat)),
      ("fullOwnedInventoryExecuted",toJson false),("jointProductionAccepted",toJson false),
      ("sourceMinimaAreNotTransitiveUpperBounds",toJson true)]).pretty
    return
  let rolePolicy? : Option Json ← match spec.rolePolicyPath with
    | some rolePath => do pure (some (← readJson rolePath))
    | none => do
      unless spec.collectThenClassify do throwError "Per-claim policy absent outside unaccepted collection"
      pure none
  let numericExemptions : Nat ← match rolePolicy? with
    | some policy => jsonField policy "numericSExemptions"
    | none => pure 0
  unless numericExemptions == 0 do throwError "Numeric exemption forbidden"
  let mut roots : Array Name := #[]
  let mut unique : Std.HashSet Name := {}
  let mut owned : Std.HashSet Name := {}
  let mut inventory : Array Json := #[]
  let mut physicalRows : Array (Name × ConstantInfo) := #[]
  let mut extraConstNames : Array Json := #[]
  let mut aliases : Array Json := #[]
  let mut provenanceAliases : Array Json := #[]
  let mut occurrences := 0
  let mut kernelTypes := 0
  let mut kernelValues := 0
  for module in inventoryModules do
    IO.eprintln s!"{spec.batch} inventory/current-kernel {module}"
    let some idx := env.getModuleIdx? module | throwError "Missing canonical module {module}"
    for ci in env.header.moduleData[idx]!.constants do
      occurrences := occurrences + 1
      let some active := env.find? ci.name | throwError "Missing active declaration {ci.name}"
      unless ci.name == active.name && declarationKind ci == declarationKind active &&
          ci.levelParams == active.levelParams && Expr.equal ci.type active.type &&
          expressionOptionEqual (ci.value? (allowOpaque := true)) (active.value? (allowOpaque := true)) &&
          ci.isUnsafe == active.isUnsafe && metadataEqual ci active &&
          scalarMetadata ci == scalarMetadata active do
        throwError "Physical/active complete CI differs {ci.name}"
      let some oi := env.getModuleIdxFor? ci.name | throwError "Missing owner {ci.name}"
      let owner := env.header.modules[oi]!.module
      if owner != module then
        provenanceAliases := provenanceAliases.push <| Json.mkObj [
           ("key",toJson (safeNameKey ci.name)),("name",toJson ci.name.toString),("moduleDataModule",toJson module.toString),
          ("actualOwner",toJson owner.toString)]
      if inventoryModules.contains owner then owned := owned.insert ci.name
      else
        aliases := aliases.push <| Json.mkObj [
         ("key",toJson (safeNameKey ci.name)),("name",toJson ci.name.toString),("moduleDataModule",toJson module.toString),
        ("actualOwner",toJson owner.toString)]
      if !unique.contains ci.name then
        unique := unique.insert ci.name
        if inventoryModules.contains owner then roots := roots.push ci.name
      physicalRows := physicalRows.push (module,ci)
    for n in env.header.moduleData[idx]!.extraConstNames do
      extraConstNames := extraConstNames.push <| Json.mkObj [("module",toJson module.toString),
        ("name",toJson n.toString),("key",toJson (safeNameKey n)),
        ("activeCIExists",toJson (env.find? n).isSome),
        ("actualOwner",toJson ((actualOwner env n).map Name.toString))]
  let mut actualOwned : Std.HashSet Name := {}
  let mut rawLoadedNames : Std.HashMap String Name := {}
  for (n,_) in env.constants.toList do
    rawLoadedNames := rawLoadedNames.insert (safeNameKey n) n
    let some oi := env.getModuleIdxFor? n | continue
    unless inventoryModules.contains env.header.modules[oi]!.module do continue
    actualOwned := actualOwned.insert n
    unless owned.contains n do throwError "Reverse owner omitted {n}"
  unless owned.size == actualOwned.size && roots.size == actualOwned.size && roots.all actualOwned.contains do
    throwError "Current owner/Kernel inventory or exact owned logical roots incomplete"
  let mut newPartialFindings : Array Json := #[]
  for n in actualOwned.toArray do
    let ci ← getConstInfo n
    let badDefinition := match ci with
      | .defnInfo d => d.safety != .safe
      | _ => false
    if ci.isUnsafe || badDefinition then
      newPartialFindings := newPartialFindings.push <| Json.mkObj [
        ("name",toJson n.toString),("key",toJson (safeNameKey n)),("kind",toJson (declarationKind ci)),
        ("actualOwner",toJson ((actualOwner env n).map Name.toString)),("isUnsafe",toJson ci.isUnsafe),
        ("scalarMetadata",scalarMetadata ci),("metadataNames",toJson ((metadata ci).1.map Name.toString)),
        ("hasAvailableValue",toJson ((ci.value? (allowOpaque := true)).isSome)),
        ("originalTypeKernelAttempted",toJson false),("originalValueKernelAttempted",toJson false),
        ("logicalSafeStopPermission",toJson false),("parentRuntimeClassificationInherited",toJson false)]
  unless newPartialFindings.isEmpty do
    -- The rejection diagnostic uses the same explicitly bound output above.
    let diagnostic := System.FilePath.mk (output ++ ".rejected-unsafe-partial.json")
    if ← diagnostic.pathExists then throwError "Preserve prior partial diagnostic"
    IO.FS.writeFile diagnostic (toJson newPartialFindings).pretty
    throwError "New owned unsafe/partial declarations rejected before Kernel; finite diagnostic {diagnostic}"
  let mut logicalValues : Std.HashSet Name := {}
  for n in actualOwned.toArray do
    let ci ← getConstInfo n
    checkSafe ci
    if let .axiomInfo _ := ci then throwError "New mathematical axiom {n} raw={safeNameKey n}"
    unless (Compiler.getImplementedBy? env n).isNone do throwError "New implementedBy override {n} raw={safeNameKey n}"
    liftTermElabM do
      let ctx ← getLCtx
      let .ok _ := Kernel.check env ctx ci.type
        | throwError "Current original owned type Kernel failure {n}; Expr suppressed"
    kernelTypes := kernelTypes + 1
    if let some value := ci.value? (allowOpaque := true) then
      liftTermElabM do
        let ctx ← getLCtx
        let .ok inferred := Kernel.check env ctx value
          | throwError "Safe original owned value Kernel failure {n}; Expr suppressed"
        let .ok true := Kernel.isDefEq env ctx inferred ci.type
          | throwError "Safe original value inferred type differs {n}"
      logicalValues := logicalValues.insert n
      kernelValues := kernelValues + 1
  let available := actualOwned.toArray.filter fun n => (env.find? n).any
    (fun ci => (ci.value? (allowOpaque := true)).isSome)
  unless kernelTypes == actualOwned.size && kernelValues == available.size do
    throwError "All current owned original type/available safe-value coverage differs"
  let mut firstRows : Std.HashSet Name := {}
  for (module,ci) in physicalRows do
    let some owner := actualOwner env ci.name | throwError "Inventory row owner absent"
    let valueChecked := logicalValues.contains ci.name && !firstRows.contains ci.name
    firstRows := firstRows.insert ci.name
    inventory := inventory.push <| Json.mkObj [
       ("key",toJson (safeNameKey ci.name)),("name",toJson ci.name.toString),("moduleDataModule",toJson module.toString),
      ("actualOwner",toJson owner.toString),("kind",toJson (declarationKind ci)),
      ("private",toJson (isPrivateName ci.name)),("newOwned",toJson (inventoryModules.contains owner)),
      ("levelParams",toJson (ci.levelParams.map Name.toString)),
      ("scalarMetadata",scalarMetadata ci),("metadataNames",toJson ((metadata ci).1.map Name.toString)),
      ("metadataExprCount",toJson (metadata ci).2.size),
      ("typeStructuralHash64",toJson (exprFingerprint ci.type)),
      ("availableValueStructuralHash64",toJson ((ci.value? (allowOpaque := true)).map exprFingerprint)),
      ("metadataExprStructuralHashes64",toJson ((metadata ci).2.map exprFingerprint)),
      ("hasAvailableValue",toJson ((ci.value? (allowOpaque := true)).isSome)),
      ("moduleDataActualRawAgreement",toJson true),
      ("newOwnerTypeKernelRequired",toJson (inventoryModules.contains owner)),
      ("valueKernelCheckedOnFirstOccurrence",toJson valueChecked)]
  let mut oldPhysical : Array Json := #[]
  let mut oldPhysicalNames : Std.HashSet Name := {}
  let mut historicalOwned : Std.HashSet Name := {}
  for idx in [:env.header.modules.size] do
    let module := env.header.modules[idx]!.module
    if inventoryModules.contains module then continue
    for ci in env.header.moduleData[idx]!.constants do
      unless unique.contains ci.name do continue
      let some active := env.find? ci.name | throwError "Old physical occurrence absent"
      unless ci.name == active.name && declarationKind ci == declarationKind active &&
          ci.levelParams == active.levelParams && Expr.equal ci.type active.type &&
          expressionOptionEqual (ci.value? (allowOpaque := true)) (active.value? (allowOpaque := true)) &&
          ci.isUnsafe == active.isUnsafe && metadataEqual ci active &&
          scalarMetadata ci == scalarMetadata active do
        throwError "Old physical duplicate has different full CI {ci.name}"
      oldPhysicalNames := oldPhysicalNames.insert ci.name
      if (actualOwner env ci.name).any inventoryModules.contains then
        historicalOwned := historicalOwned.insert ci.name
      oldPhysical := oldPhysical.push <| Json.mkObj [
         ("key",toJson (safeNameKey ci.name)),("name",toJson ci.name.toString),("oldPhysicalModule",toJson module.toString),
        ("completeCIMetadataEqual",toJson true)]
  let mut literalRoots : Array Name := #[]
  for literalModule in toolStrings.map String.toName do
    let some moduleIdx := env.getModuleIdx? literalModule | throwError "Original literal module absent"
    literalRoots := literalRoots ++ env.header.moduleData[moduleIdx]!.constants.filterMap fun ci =>
      if actualOwned.contains ci.name then some ci.name else none

  let namedParentWholeRows : Array Json ← jsonField contract "parentWholeValueSpecifications"
  let extraParentTypeRows : Array Json ← jsonField contract "additionalParentTypeSpecifications"
  let anonymousWholeRows : Array Json ← jsonField contract "anonymousWholeValueSpecifications"
  let expressionWholeRows : Array Json ← jsonField contract "namedWholeExpressionSpecifications"
  let dataFieldRows : Array Json ← jsonField contract "additionalExactDataFieldSpecifications"
  let parentWholeRows := namedParentWholeRows ++ extraParentTypeRows ++ anonymousWholeRows ++ expressionWholeRows ++ dataFieldRows
  let mut supplementalParentRoots : Array Name := #[]
  for row in parentWholeRows do
    let target : String ← jsonField row "target"
    if !actualOwned.contains target.toName && !supplementalParentRoots.contains target.toName then
      supplementalParentRoots := supplementalParentRoots.push target.toName
  let (fresh,stopped) ← incrementalSafety env boundary physical cache (roots ++ supplementalParentRoots)
  let mut freshAxioms : Array String := #[]
  for n in fresh.toArray do
    if let some (.axiomInfo _) := env.find? n then freshAxioms := freshAxioms.push n.toString
  let familyRows : Array Json ← jsonField contract "familySpecifications"
  let anonymousRows : Array Json ← jsonField contract "anonymousFullTypeSpecifications"
  let valueRows : Array Json ← jsonField contract "independentWholeValues"
  for row in familyRows do
    let literal : String ← jsonField row "literal"
    let target : String ← jsonField row "target"
    unless actualOwned.contains literal.toName && logicalValues.contains literal.toName && actualOwned.contains target.toName do
      throwError "Original named literal omitted from owned inventory"
  for row in extraParentTypeRows do
    let literal : String ← jsonField row "literal"
    let target : String ← jsonField row "target"
    unless actualOwned.contains literal.toName && logicalValues.contains literal.toName do
      throwError "Original additional parent-type literal omitted from current T/V Kernel inventory"
    if actualOwned.contains target.toName then
      throwError "Original accepted-parent type target incorrectly classified as current owned"
  for row in anonymousRows do
    let target : String ← jsonField row "target"
    unless actualOwned.contains target.toName do throwError "Actual anonymous-spec target omitted from owned inventory"
  for row in valueRows do
    let witness : Option String ← jsonField row "witness"
    let literal : String ← jsonField row "expected"
    let target : String ← jsonField row "target"
    unless logicalValues.contains literal.toName && logicalValues.contains target.toName do
      throwError "Whole actual or original expected body omitted from current value Kernel"
    if let some n := witness then
      unless logicalValues.contains n.toName do throwError "Original named whole proof omitted from current value Kernel"
  let (roles,roleDiagnostics,roleFailureCount) ← currentRoles env boundary physical cache roleOnlyReads contract vocabulary rolePolicy?
  let roleDiagnosticPath := (System.FilePath.mk output).withFileName "role-diagnostic.json"
  if ← roleDiagnosticPath.pathExists then throwError "Preserve earlier all-role diagnostic"
  IO.FS.writeFile roleDiagnosticPath (Json.mkObj [
    ("status",toJson (if roleFailureCount == 0 then "passed_complete_role_contracts" else "failed_complete_role_contracts")),
    ("targets",toJson roleDiagnostics),("mismatches",toJson roleFailureCount),
    ("currentOwnedKernelChecksAlreadyCompleted",toJson kernelTypes),
    ("rolePhaseKernelChecksExecuted",toJson (0 : Nat)),("allFixedRoleTargetsVisitedBeforeUnifiedFailure",toJson true)]).pretty
  unless roleFailureCount == 0 || spec.collectThenClassify do throwError "{roleFailureCount} current role contracts differ; full bounded diagnostic saved"
  let mut selectedOwners : Std.HashSet Name := {}
  for n in fresh.toArray ++ (← roleOnlyReads.get).toArray do
    if let some o := actualOwner env n then selectedOwners := selectedOwners.insert o
  for (_,r) in stopped.toList do
    let o : String ← jsonField r "owner"
    selectedOwners := selectedOwners.insert o.toName
  for o in inventoryModules do selectedOwners := selectedOwners.insert o
  -- Inventory-only old reexports are not logical roots, but their actual owner
  -- artifacts remain bound for the complete physical/active CI observation.
  for (_,ci) in physicalRows do
    if let some owner := actualOwner env ci.name then selectedOwners := selectedOwners.insert owner
  let mut loaded : Array Json := #[]
  for item in env.header.modules do
    unless selectedOwners.contains item.module do continue
    let artifact ← Lean.findOLean item.module
    loaded := loaded.push <| Json.mkObj [
      ("module",toJson item.module.toString),("olean",toJson artifact.toString)]
  let stoppedRows := stopped.toList.toArray.map (·.2)
  let actualMathCount := (actualOwned.toArray.filter fun n =>
    (actualOwner env n).any modules.contains).size
  let mut necessaryOldFreshMetadata : Array Json := #[]
  for n in fresh.toArray do
    let some ci := env.find? n | throwError "Fresh metadata disappeared"
    let some owner := actualOwner env n | continue
    if inventoryModules.contains owner then continue
    let raw ← physicalCI env physical n owner
    let physicalEqual := raw.any (fun original => rawCIEqual original ci)
    if raw.isSome && !physicalEqual then throwError "Necessary old available physical/active CI mismatch {n}"
    necessaryOldFreshMetadata := necessaryOldFreshMetadata.push <| Json.mkObj [
      ("name",toJson n.toString),("key",toJson (safeNameKey n)),("kind",toJson (declarationKind ci)),
      ("owner",toJson owner.toString),("private",toJson (isPrivateName n)),
      ("hasAvailableValue",toJson ((ci.value? (allowOpaque := true)).isSome)),
      ("metadataNames",toJson ((metadata ci).1.map Name.toString)),
      ("metadataExprCount",toJson (metadata ci).2.size),("scalarMetadata",scalarMetadata ci),
      ("freshMetadataChecked",toJson true),("oldAcceptedKernelRepeated",toJson false),
      ("physicalCIAvailable",toJson raw.isSome),("completePhysicalActiveCIEqual",toJson physicalEqual),
      ("historicalSafetyStopPermissionGranted",toJson false)]
  let roleMisses ← roleOnlyReads.get
  let oldRoleMisses := roleMisses.toArray.filter fun n =>
    (actualOwner env n).any fun o => !inventoryModules.contains o
  let newRoleMisses := roleMisses.toArray.filter fun n =>
    (actualOwner env n).any inventoryModules.contains
  let unknownRoleMisses := roleMisses.toArray.filter fun n => (actualOwner env n).isNone
  unless oldRoleMisses.size + newRoleMisses.size + unknownRoleMisses.size == roleMisses.size do
    throwError "Role-reference cache miss partition incomplete"

  let partitions : Json ← jsonField contract "fixedFamilyPartition"
  let result := Json.mkObj [
    ("status",toJson (if spec.collectThenClassify then "collected_owned_kernel_roles_unaccepted" else "passed_shared_parameterized_current_production")),("batch",toJson spec.batch),
    ("semanticRoleAcceptancePending",toJson spec.collectThenClassify),
    ("modules",toJson moduleStrings),("inventoryModules",toJson (inventoryModules.map Name.toString)),
    ("actualMathematicalOwned",toJson actualMathCount),("actualLiteralOwned",toJson (actualOwned.size-actualMathCount)),
    ("moduleDataOccurrences",toJson occurrences),("moduleDataUniqueNames",toJson unique.size),
    ("actualNewOwned",toJson actualOwned.size),("moduleDataInventory",toJson inventory),
    ("oldOwnerReexports",toJson aliases),("moduleDataProvenanceAliases",toJson provenanceAliases),
    ("oldPhysicalReoccurrences",toJson oldPhysical),("extraConstNameObservations",toJson extraConstNames),
    ("logicalSafetyRootCount",toJson roots.size),
    ("supplementalParentWholeMetadataRoots",toJson (supplementalParentRoots.map Name.toString)),
    ("supplementalParentRootsGrantNoNewStopOrKernelPermission",toJson true),("logicalSafetyRootsAreExactCurrentOwned",toJson true),
    ("inventoryOnlyOldOwnerReexportsAreNotLogicalRoots",toJson true),
    ("actualOwnedAvailableValues",toJson available.size),("typeCurrentKernelChecks",toJson kernelTypes),
    ("valueCurrentKernelChecks",toJson kernelValues),("allOwnedOriginalTypesKernelPass",toJson true),
    ("allSafeAvailableOriginalValuesKernelPass",toJson true),("allOwnedValuesKernelPass",toJson true),
    ("newUnsafeOrPartialFindings",toJson newPartialFindings),("newRuntimeExceptions",toJson newPartialFindings.size),
    ("unexpectedRuntimeExceptions",toJson newPartialFindings.size),("parentRuntimeExceptionClassificationInherited",toJson false),
    ("acceptedRuntimeLogicalSafeStopPermissionGranted",toJson false),
    ("acceptedRuntimeRawKeysExcludedFromLogicalStops",toJson boundary.rejectedRuntimeKeys.toArray),
    ("incrementalSafetyFreshDeclarations",toJson fresh.size),("incrementalSafetyBoundaryNames",toJson stopped.size),
    ("incrementalSafetyActualFrontierVisited",toJson (fresh.size+stopped.size)),
    ("safetyBoundaryEntries",toJson stoppedRows),("freshAxioms",toJson (freshAxioms.qsort (· < ·))),
    ("acceptedBoundaryAxiomUpperBound",toJson (#["Classical.choice","Quot.sound","propext"] : Array String)),
    ("completeSafetyCoverageByDeltaAndAcceptedBoundaries",toJson true),
    ("newFullClosureCountComputed",toJson false),("fullUnfilteredProofTypeMetadataClosure",Json.null),
    ("necessaryUnlicensedOldFreshMetadata",toJson necessaryOldFreshMetadata),
    ("necessaryUnlicensedOldKernelChecks",toJson (#[] : Array Json)),
    ("roleOnlyOldReferenceReads",toJson oldRoleMisses.size),("roleReferenceCacheMissReads",toJson roleMisses.size),
    ("roleReferenceCacheNewOwnedMissReads",toJson newRoleMisses.size),
    ("roleReferenceCacheUnknownOwnerMissReads",toJson unknownRoleMisses.size),
    ("roleCachePartitionIsActuallyOwnerChecked",toJson true),
    ("oldKernelChecksExecuted",toJson (0 : Nat)),("oldAcceptedKernelChecksRepeated",toJson (0 : Nat)),
    ("oldKernelChecksRepeated",toJson (0 : Nat)),("oldWholeSafetyOrRolesReplayed",toJson false),
    ("familySignatures",family),("completeFamilySignaturesCheckedBeforeOwnedKernel",toJson true),
    ("completeOriginalNamedTypes",toJson (← jsonField partitions "catalogNamedTypes" : Nat)),("completeOriginalAnonymousTypes",toJson (← jsonField partitions "catalogAnonymousTypes" : Nat)),
    ("originalNamedWholeEquations",toJson (← jsonField partitions "strongNamedNewWhole" : Nat)),("originalAnonymousWholeEquations",toJson (← jsonField partitions "anonymousWhole" : Nat)),
    ("additionalOriginalParentTypes",toJson (← jsonField partitions "additionalParentTypes" : Nat)),("additionalExactDataFieldEquations",toJson (← jsonField partitions "additionalExactDataFields" : Nat)),
    ("additionalParentTargetsClaimedCurrentOwnedKernelChecked",toJson false),
    ("additionalNormalizations",toJson (← jsonField partitions "additionalNormalizations" : Nat)),("allFamilyLiteralsAndWholeWitnessesCurrentOwnedKernelChecked",toJson false),
    ("allActualTargetsAndOriginalNamedWholeBodiesCurrentOwnedKernelChecked",toJson true),
    ("anonymousProofsCertifiedByOriginalCompleteChecksCompilationNotInventedCI",toJson true),
    ("roles",toJson roles),("roleDiagnosticTargets",toJson roles.size),("roleDiagnosticMismatches",toJson roleFailureCount),
    ("actualInterfaceConstructionUses",toJson interfaceConstructions),
    ("sourceMinimaAndCurrentTransitiveBoundsSeparated",toJson true),
    ("sourceScopeContractsChecked",toJson true),("authorRelativeParentDoesNotInferCurrentOwner",toJson true),
    ("unresolvedConclusionsAreNotDischargedByThisCollector",toJson true),
    ("noCompleteExprSerialized",toJson true),("sourceConceptRoutesAreNotCurrentExprAudit",toJson true),
    ("loadedModuleArtifacts",toJson loaded)]
  IO.FS.writeFile output result.pretty
  IO.eprintln s!"{spec.batch} PASS: {actualOwned.size} owners; {kernelValues} values; {roles.size} roles"
