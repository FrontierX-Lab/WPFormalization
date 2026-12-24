import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual

/-! The actual canonical module twisted by the original normalized
conductor has finite-dimensional true global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf
open WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev I := actualNormalizedComponentConductorIdealModule q e j

private theorem normalizedSeparated (hNodal : AtWorstNodal q) : (N e j).IsSeparated := by
  let _ := (actualNormalizedComponentPrestableFieldFibre q e j hNodal).proper
  refine ⟨?_⟩
  rw [← terminal.comp_from (r q e j)]
  infer_instance

set_option maxRecDepth 2600 in
set_option maxHeartbeats 2000000 in
-- Use the native finite H¹ of the literal original conductor ideal.
/-- Actual global sections of the genuine normalized canonical
line with conductor poles are finite over the original ground field. -/
theorem actualNormalizedConductorTwist_globalSections_finite
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let _ := normalizedSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (I q e j) (actualCanonicalModuleAtlasLine A)
    Module.Finite K (((affineGroundModuleSheafFunctor (r q e j)).obj L).obj.obj (op ⊤)) := by
  let _ := normalizedSeparated q e j hNodal
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let _ : IsProper (r q e j) := P.proper
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  classical
  choose U hU F using actualNormalizedComponentConductorIdealModule_rankOneFrames q e j hNodal hDim
  let W (x : N e j) := (U x).val
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let F₁ (x : N e j) := actualOpenFrame_ofScheme (F x).some
  let a (x : N e j) : SheafOfModules.free (R := (N e j).ringCatSheaf.over (W x)) PUnit ≅
      (I q e j).over (W x) :=
    coproductUniqueIso (fun _ : PUnit ↦ SheafOfModules.unit ((N e j).ringCatSheaf.over (W x))) ≪≫
      (F₁ x).symm
  let L : SheafOfModules.LocalGeneratorsData (I q e j) :=
    { I := N e j
      X := W
      coversTop := (Opens.coversTop_iff (N e j) W).mpr hW
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (a x).hom }
  have hL : L.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (a x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (a x).isIso_hom
  let _ := hL
  let _ : (I q e j).IsLocallyFree := L.isLocallyFree
  let _ : (I q e j).IsQuasicoherent := inferInstance
  let _ : Module.Finite K (actualNativeAffineModuleCohomology (r q e j) (I q e j) 1) :=
    actualNodalCurve_framedModule_nativeH1_finite (r q e j) P (I q e j) W F₁ hW
  obtain ⟨E⟩ := exists_actualPrestableCanonicalGlobalHomSectionsEquivNativeH1Dual
    (r q e j) P A (I q e j) W F₁ hW
  exact Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective

end WP.AlgebraicGeometry.MarkedCurves
