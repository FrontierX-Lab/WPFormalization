import Papers.WP.Proof.AlgebraicGeometry.ActualDenseProjectiveGraphDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveNonconstantChart
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteBirationalChartDefect
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineLaurentDifference

/-! Native first structure cohomology is finite on the original proper
integral curve by comparison with an actual finite graph over the line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem scheme_nontrivial_of_dimension_one {X : Scheme.{0}}
    (hDim : topologicalKrullDim X = 1) : Nontrivial ↥X := by
  cases subsingleton_or_nontrivial ↥X with
  | inr h => exact h
  | inl h =>
    let := h
    have hZ := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [hDim] at hZ
    norm_num at hZ

private theorem actualFiniteLine_structureNativeH1_finite {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ projectiveLine K) [IsFinite f] :
    Module.Finite K (nativeStructureCohomology (f ≫ lineStructureMorphism K) 1) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit ↦ O)
  let : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance
  let V (_ : PUnit) : X.Opens := ⊤
  have hV : iSup V = ⊤ := by simp [V]
  exact actualFiniteProjectiveLine_framedModule_nativeH1_finite f O V (fun _ => Iso.refl _) hV

set_option maxHeartbeats 1500000 in
-- Both finite projections are constructed from the same original graph closure.
/-- Native H¹ of an original proper integral curve is finite if a genuine
affine chart has a nonconstant morphism to the original projective line. -/
theorem actualProperIntegralCurve_nativeH1_finite_of_nonconstantChart
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X = 1)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (a : U.toScheme ⟶ projectiveLine K)
    (ha : U.ι ≫ q = a ≫ lineStructureMorphism K) {x y : ↥U.toScheme}
    (hne : a x ≠ a y) : Module.Finite K (nativeStructureCohomology q 1) := by
  let p := lineStructureMorphism K
  let : IsProper p := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let T := pullback q p
  let qT : T ⟶ Spec (CommRingCat.of K) := pullback.fst q p ≫ q
  let : IsProper qT := inferInstanceAs (IsProper (pullback.fst q p ≫ q))
  let : T.IsSeparated := ⟨by rw [← terminal.comp_from qT]; infer_instance⟩
  let : IsAffine U.toScheme := hU
  let : QuasiCompact (pullback.lift U.ι a ha) := quasiCompact_of_compactSpace _
  let Z := actualDenseChartGraphClosure q p U a ha
  let e := actualDenseChartGraphClosure_projection q p U a ha
  let f := actualDenseChartGraphClosure_ambient q p U a ha
  let j := actualDenseChartGraphClosure_chart q p U a ha
  let : IsIntegral Z := actualDenseChartGraphClosure_isIntegral q p U a ha
  let : IsProper e :=
    inferInstanceAs (IsProper (actualDenseChartGraphClosure_projection q p U a ha))
  let : IsProper f := inferInstanceAs
    (IsProper ((pullback.lift U.ι a ha).imageι ≫ pullback.snd q p))
  let : IsProper (e ≫ q) := inferInstance
  let : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace (e ≫ q)
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (e ≫ q)
  let : IsNoetherian Z := ⟨⟩
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : Nontrivial ↥X := scheme_nontrivial_of_dimension_one hDim
  have hDense : Dense (U : Set X) :=
    U.isOpen.dense (show (U : Set X).Nonempty by simpa using ‹Nonempty U›)
  let : Surjective e := actualDenseChartGraphClosure_projection_surjective q p U a ha hDense
  let : IsDominant e := inferInstance
  have hZ := actualDenseProjectiveGraph_dimensionLeOne q U a ha hDim.le
  let : IsFinite e := actualIntegralCurve_properDominant_isFinite e hZ hDim.le inferInstance
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  have hP := (line_dimension K).le
  have hComp : j ≫ f = a := actualDenseChartGraphClosure_chart_ambient q p U a ha
  have hf : f (j x) ≠ f (j y) := by
    simpa only [← Scheme.Hom.comp_apply, hComp] using hne
  let : IsDominant f := actualIntegralCurve_properNonconstant_isDominant f hP hf
  let : IsFinite f := actualIntegralCurve_properDominant_isFinite f hZ hP ⟨_, _, hf⟩
  have hFin := actualFiniteLine_structureNativeH1_finite f
  have hGround : e ≫ q = f ≫ p := actualDenseChartGraphClosure_ground q p U a ha
  let : Module.Finite K (nativeStructureCohomology (e ≫ q) 1) := hGround ▸ hFin
  let : IsIso (e.stalkMap (genericPoint ↥Z)) :=
    actualDenseChartGraphClosure_projection_genericStalk_isIso q p U a ha
  exact actualNativeStructureH1_finite_of_finiteBirational q e hDim.le
    (ConcreteCategory.bijective_of_isIso (e.stalkMap (genericPoint ↥Z))).surjective

/-- The original native structure H¹ of every proper integral curve of
dimension one over a field is finite over that field. -/
theorem actualProperIntegralCurve_nativeH1_finite
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X = 1) :
    Module.Finite K (nativeStructureCohomology q 1) := by
  obtain ⟨U, hU, hN, a, ha, x, y, hne⟩ :=
    exists_actualIntegralCurve_nonconstantProjectiveLineChart q hDim
  let := hN
  exact actualProperIntegralCurve_nativeH1_finite_of_nonconstantChart q hDim U hU a ha hne

end WP.AlgebraicGeometry.MarkedCurves
