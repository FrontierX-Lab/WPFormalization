import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra

/-! Each actual degree of the original normalized component's framed section ring is finite. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1400000 in
-- Retain the literal ground module after changing the composition of the finite projection.
/-- The actual original power sections of a framed line on a prestable field fibre are finite. -/
theorem actualPrestableFieldFibre_framedPowerSections_finite
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) {g : ℕ} (P : PrestableFieldFibre q g)
    (M : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ j, M.over (O j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O j)))
    (hO : iSup O = ⊤) (d : ℕ) :
    Module.Finite K (actualAffinePowerSections q O
      (fun i j => actualOpenFrameTransition O F i j) d) := by
  let t (i j : ι) : Γ(X, O i ⊓ O j) := (actualOpenFrameTransition O F i j : Γ(X, O i ⊓ O j)) ^ d
  let N := actualZariskiGluedLine O t
  let : N.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let : N.IsQuasicoherent := inferInstance
  let J : ∀ j, N.over (O j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O j)) :=
    actualZariskiGluedLine_overFrame O t (by
      intro i
      dsimp only [t]
      rw [map_pow, actualOpenFrameTransition_diagonal O F i, one_pow]) (by
      intro i j k
      dsimp only [t]
      rw [map_pow, map_pow, map_pow, ← mul_pow, actualOpenFrameTransition_cocycle O F i j k
        inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)])
  obtain ⟨a, ha, hfin, hflat⟩ := exists_actualNodalCurve_finiteFlatProjectiveLineMap q P
  let : IsFinite a := hfin
  let : Flat a := hflat
  exact ha ▸ actualFiniteFlatProjectiveLine_framedModule_globalSections_finite a N O J hO

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q

/-- The finite sections are those of the original normalized component itself,
with the original field structure and without a stability assumption on that component. -/
theorem actualNormalizedComponent_framedPowerSections_finite
    (hNodal : AtWorstNodal q) (M : (N e j).Modules) {ι : Type} (O : ι → (N e j).Opens)
    (F : ∀ a, M.over (O a) ≅ SheafOfModules.unit ((N e j).ringCatSheaf.over (O a)))
    (hO : iSup O = ⊤) (d : ℕ) :
    Module.Finite K (actualAffinePowerSections (r q e j) O
      (fun a b => actualOpenFrameTransition O F a b) d) :=
  actualPrestableFieldFibre_framedPowerSections_finite (r q e j)
    (actualNormalizedComponentPrestableFieldFibre q e j hNodal) M O F hO d

end WP.AlgebraicGeometry.MarkedCurves
