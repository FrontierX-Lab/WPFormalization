import Papers.WP.Challenge.Main
import Papers.WP.MainResult
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

/-! Compare the parameterized theorem and both geometric statements with the
independent challenge and its literal genus cutoff. Require closed proofs
throughout, including the registered Painlevé theorem. -/

open Lean Elab Command Meta
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- Traverse the entire imported proof graph separately for each of the three theorem roots.
run_cmd do
  let env := (← getEnv).setExporting false
  let target := ``WP.V5.Task2.HigherOrder.absolute_expansion
  let painleve := ``WP.External.PainleveAnalytic.exists_gikm_data
  let challenge := ``Papers.WP.Challenge.absoluteExpansion
  let main := ``WP.actual_theorem_one_one
  let cutoff := ``WP.actual_theorem_one_one_linear_floor
  let theory := ``jointTheory
  let geometry := ``jointGeometry
  let some (.thmInfo external) := env.find? painleve
    | throwError "Missing reviewed Painlevé theorem"
  unless external.type.hash == 1324889281 do
    throwError "The registered Painlevé type differs from the frozen G1 closure"
  let some (.thmInfo actual) := env.find? target
    | throwError "Missing theorem {target}"
  let some (.thmInfo realized) := env.find? main
    | throwError "Missing theorem {main}"
  let some (.thmInfo linear) := env.find? cutoff
    | throwError "Missing theorem {cutoff}"
  liftTermElabM do
    let independent ← mkConstWithFreshMVarLevels challenge
    let expected ← forallTelescope (← inferType independent) fun parameters _ =>
      mkForallFVars parameters (mkAppN independent parameters)
    unless ← isDefEq actual.type expected do
      throwError "Theorem 1.1 differs from the independent challenge statement"
    forallTelescope actual.type fun parameters _ => do
      unless parameters.size == 2 do
        throwError "Theorem 1.1 has {parameters.size} parameters, expected two"
      for argument in parameters do
        let parameter ← argument.fvarId!.getDecl
        unless parameter.binderInfo == .default do
          throwError "Expected an explicit theorem parameter: {parameter.userName}"
    let applied := mkApp2 (← mkConstWithFreshMVarLevels challenge)
      (mkConst theory) (mkConst geometry)
    unless ← isDefEq realized.type applied do
      throwError "The geometric theorem does not realize the independent challenge"
    let statement ← Term.elabTerm (← `(
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
        ∀ t : ℝ, 0 < t → t ≤ δ →
          ∃ a : ℝ, 0 < a ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
            |WP.External.cuspVolume jointGeometry g n / WP.leadingVolume g n -
              ∑ j ∈ Finset.range (⌊t * g⌋₊ + 1),
                WP.HigherOrder.absoluteCoefficient jointTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
                C * Real.exp (-a * g))) (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let statement ← instantiateMVars statement
    if statement.hasMVar then throwError "Unresolved metavariable in the genus cutoff"
    unless ← isDefEq linear.type statement do
      throwError "The literal floor theorem differs from the independent genus cutoff"
    for info in [realized, linear] do
      unless info.levelParams.isEmpty do
        throwError "Unexpected universe parameters in {info.name}"
      forallTelescope info.type fun parameters _ => do
        unless parameters.isEmpty do
          throwError "Unexpected parameters in {info.name}"
      for c in [theory, geometry] do
        unless info.type.getUsedConstants.contains c do
          throwError "{info.name} does not name the actual object {c}"
  let standard := [`propext, `Classical.choice, `Quot.sound]
  for (root, replay) in [(actual, `Papers.WP.Challenge.kernelReplay),
      (realized, `Papers.WP.Challenge.kernelReplayActual),
      (linear, `Papers.WP.Challenge.kernelReplayLinearFloor)] do
    for constant in root.type.getUsedConstants do
      let axioms ← liftCoreM (collectAxioms constant)
      unless axioms.all (· ∈ standard) do
        throwError "Unexpected signature axioms for {constant}: {axioms}"
    let axioms ← liftCoreM (collectAxioms root.name)
    unless axioms.all (· ∈ standard) do
      throwError "Unexpected proof axioms for {root.name}: {axioms}"
    let mut unseen := #[root.name]
    let mut seen : NameSet := {}
    while let some name := unseen.back? do
      unseen := unseen.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing dependency {name}"
      let body := info.value? (allowOpaque := true)
      match info with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless body.isSome do throwError "Missing dependency body {name}"
      | .axiomInfo _ =>
        unless name ∈ standard do throwError "Unapproved axiom {name}"
      | _ => pure ()
      if info.type.hasSorry then throwError "Direct statement admission in {name}"
      if body.any Expr.hasSorry then throwError "Direct proof admission in {name}"
      let constructors := match info with
        | .inductInfo data => data.ctors.toArray
        | _ => #[]
      unseen := unseen ++ info.type.getUsedConstants ++
        (body.map Expr.getUsedConstants).getD #[] ++ constructors
    unless seen.contains painleve && seen.contains target do
      throwError "Missing registered dependency of {root.name}"
    if root.name == cutoff && !seen.contains main then
      throwError "The literal cutoff proof does not use {main}"
    let witness := { root with name := replay }
    match env.addDeclCore 0 20000 (.thmDecl witness) none with
    | .error error =>
      throwError "Kernel rejected {root.name}: {error.toMessageData (← getOptions)}"
    | .ok _ =>
      logInfo m!"Replayed {root.name}, type hash {root.type.hash}, visited {seen.size}"
      logInfo m!"Proof axioms of {root.name}: {axioms}"
