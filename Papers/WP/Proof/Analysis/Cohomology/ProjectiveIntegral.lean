import Papers.WP.Proof.Analysis.Cohomology.CutoffWedge
import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionTwoForm

/-! Integration of actual global two-forms using the concrete two-chart smooth
partition. All integrability and linearity properties are proved. -/
noncomputable section
namespace WP.Geometry.ProjectiveStokes
open ProjectiveDeRham SmoothForms FubiniStudy MeasureTheory
open scoped ContDiff

def formDensity (w : atlasForms 2) (i : Bool) (z : ℂ) : ℂ :=
  (w.val i).val z ![1, Complex.I]

theorem formDensity_smooth (w : atlasForms 2) (i : Bool) : ContDiff ℝ ∞ (formDensity w i) :=
  (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1, Complex.I]).contDiff (n := ∞) |>.comp
    (smooth ℂ ℂ (w.val i))

theorem finiteDensity_integrable (w : atlasForms 2) :
    Integrable (fun z => finiteCutoff z • formDensity w false z) :=
  compactWeight_integrable _ finiteCutoff_smooth.continuous finiteCutoff_compact _
    (formDensity_smooth w false).continuous

theorem infinityDensity_integrable (w : atlasForms 2) :
    Integrable (fun z => infinityCutoff z • formDensity w true z) :=
  compactWeight_integrable _ infinityCutoff_smooth.continuous infinityCutoff_compact _
    (formDensity_smooth w true).continuous

/-- The genuine compact-manifold integral, computed with an explicit smooth
partition in the actual two projective charts. -/
def integrateTwo (w : atlasForms 2) : ℂ :=
  (∫ z : ℂ, finiteCutoff z • formDensity w false z) +
    ∫ z : ℂ, infinityCutoff z • formDensity w true z

def projectiveIntegral : atlasForms 2 →ₗ[ℝ] ℂ where
  toFun := integrateTwo
  map_add' w v := by
    change (∫ z : ℂ, finiteCutoff z • (formDensity w false z + formDensity v false z)) +
      (∫ z : ℂ, infinityCutoff z • (formDensity w true z + formDensity v true z)) = _
    simp_rw [smul_add]
    rw [integral_add (finiteDensity_integrable w) (finiteDensity_integrable v),
      integral_add (infinityDensity_integrable w) (infinityDensity_integrable v)]
    change _ = integrateTwo w + integrateTwo v
    unfold integrateTwo
    abel
  map_smul' r w := by
    change (∫ z : ℂ, finiteCutoff z • (r • formDensity w false z)) +
      (∫ z : ℂ, infinityCutoff z • (r • formDensity w true z)) = r • integrateTwo w
    simp_rw [smul_comm _ r, integral_smul]
    exact (smul_add r _ _).symm

theorem integrateTwo_eq_projectiveIntegral (w : atlasForms 2) :
    integrateTwo w = projectiveIntegral w := rfl

/-- The overlap terms have opposite integrals, proved by actual inversion
change of variables and the genuine tensor pullback identity. -/
theorem residual_integrals_cancel (a : atlasForms 1) :
    (∫ z : ℂ, cutoffResidual infinityCutoff (a.val true) z) =
      -(∫ z : ℂ, cutoffResidual finiteCutoff (a.val false) z) := by
  have hi := ComplexInversion.integral_actual_inverse_twoForm
    (cutoffWedge infinityCutoff (a.val true))
  calc
    _ = ∫ z : ℂ, ((cutoffWedge infinityCutoff (a.val true) z⁻¹).compContinuousLinearMap
        (fderiv ℝ (fun x : ℂ => x⁻¹) z)) ![1, Complex.I] := by
      simpa only [cutoffWedge_basis] using hi.symm
    _ = ∫ z : ℂ, -cutoffResidual finiteCutoff (a.val false) z := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
      rw [cutoffWedge_overlap a z hz, ContinuousAlternatingMap.neg_apply, cutoffWedge_basis]
    _ = _ := integral_neg _

/-- Stokes on the actual compact projective line. The proof consists of actual
local integration by parts and cancellation under the true chart transition. -/
theorem projective_stokes (a : atlasForms 1) : projectiveIntegral (atlasDifferential 1 a) = 0 := by
  change (∫ z : ℂ, finiteCutoff z • extDeriv (a.val false).val z ![1, Complex.I]) +
    (∫ z : ℂ, infinityCutoff z • extDeriv (a.val true).val z ![1, Complex.I]) = 0
  rw [integral_cutoff_extDeriv _ finiteCutoff_smooth finiteCutoff_compact,
    integral_cutoff_extDeriv _ infinityCutoff_smooth infinityCutoff_compact,
    residual_integrals_cancel]
  abel

/-- The actual integral descends to actual degree-two de Rham cohomology. -/
def projectivePairing : ProjectiveH2 →ₗ[ℝ] ℂ :=
  exactTwoForms.liftQ projectiveIntegral (by
    rintro w ⟨a, rfl⟩
    exact projective_stokes a)

@[simp] theorem projectivePairing_twoClass (w : atlasForms 2) :
    projectivePairing (twoClass w) = projectiveIntegral w := rfl

end WP.Geometry.ProjectiveStokes
