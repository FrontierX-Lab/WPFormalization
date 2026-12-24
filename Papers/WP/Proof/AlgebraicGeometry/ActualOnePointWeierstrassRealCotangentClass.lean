import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentChern
import Papers.WP.Proof.Analysis.Cohomology.ActualRingPairing

/-! The marked Chern representative in the real cohomology of the coarse projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.Geometry.FubiniStudy WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The ordinary real de Rham representative of the descended marked curvature. -/
def markedShortCotangentForm : atlasForms 2 := (1 / 12 : ℝ) • normalizedCurvatureForm

private theorem normalizedCurvatureForm_apply (i : Bool) (z : ℂ) (v : Fin 2 → ℂ) :
    (normalizedCurvatureForm.val i).val z v =
      (Complex.I / (2 * Real.pi)) * extDeriv connectionForm z v := by
  change scalarCoefficient ((constantFunction (Complex.I / (2 * Real.pi))).val i) z •
    extDeriv connectionForm z v = _
  simp only [constantFunction_value, smul_eq_mul]

/-- In either projective coordinate the true normalized marked curvature is the
pullback of the same ordinary smooth two-form along the actual chart power. -/
theorem markedShortCotangentForm_chart (i : Bool) (m : ℕ) (z : ℂ) :
    (((markedShortCotangentForm.val i).val (z ^ m)).compContinuousLinearMap
      (fderiv ℝ (fun w : ℂ => w ^ m) z) ![1, Complex.I]).re =
      (Complex.I / (2 * Real.pi) *
        extDeriv (cotangentPowerConnection m) z ![1, Complex.I]).re := by
  let dp := fderiv ℝ (fun w : ℂ => w ^ m) z
  have h : dp ∘ (![1, Complex.I] : Fin 2 → ℂ) = ![dp 1, dp Complex.I] := by
    funext j
    fin_cases j <;> rfl
  rw [cotangentPowerConnection_curvature]
  change (((1 / 12 : ℝ) • (normalizedCurvatureForm.val i).val (z ^ m)).compContinuousLinearMap
    dp ![1, Complex.I]).re = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, h, normalizedCurvatureForm_apply]
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  rfl

/-- A real cycle with only the marked curvature component in degree two. -/
def markedShortCotangentCycle : realProjectiveDGA.evenCycles :=
  (1 / 12 : ℝ) • realCurvatureCycle

theorem markedShortCotangentCycle_form :
    markedShortCotangentCycle.val.val.2.2 = markedShortCotangentForm := rfl

/-- The ordinary marked class in the genuine real projective de Rham ring. -/
def markedShortCotangentClass : RealProjectiveCohomology :=
  realProjectiveDGA.evenToTotal (realProjectiveDGA.evenClassMap markedShortCotangentCycle)

theorem markedShortCotangentClass_ordinaryPairing :
    realTotalPairing markedShortCotangentClass = 1 / 12 := by
  let classMap := realProjectiveDGA.evenClassMap.toLinearMap
  let toTotal := realProjectiveDGA.evenToTotal.toLinearMap
  have hClass : classMap ((1 / 12 : ℝ) • realCurvatureCycle) =
      (1 / 12 : ℝ) • classMap realCurvatureCycle := by
    change realProjectiveDGA.evenClassMap ((1 / 12 : ℝ) • realCurvatureCycle) =
      (1 / 12 : ℝ) • realProjectiveDGA.evenClassMap realCurvatureCycle
    rw [Algebra.smul_def (1 / 12 : ℝ) realCurvatureCycle,
      Algebra.smul_def (1 / 12 : ℝ) (realProjectiveDGA.evenClassMap realCurvatureCycle),
      map_mul, AlgHom.commutes]
  have hTotal : toTotal ((1 / 12 : ℝ) • classMap realCurvatureCycle) =
      (1 / 12 : ℝ) • toTotal (classMap realCurvatureCycle) :=
    toTotal.map_smulₛₗ (1 / 12) (classMap realCurvatureCycle)
  have hPairing := realTotalPairing.map_smulₛₗ (1 / 12 : ℝ)
    (toTotal (classMap realCurvatureCycle))
  change realTotalPairing (toTotal (classMap ((1 / 12 : ℝ) • realCurvatureCycle))) = _
  rw [hClass, hTotal, hPairing]
  change (1 / 12 : ℝ) • realTotalPairing (realProjectiveDGA.evenToTotal realCurvatureClass) = _
  rw [realTotalPairing_curvature, smul_eq_mul, mul_one]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
