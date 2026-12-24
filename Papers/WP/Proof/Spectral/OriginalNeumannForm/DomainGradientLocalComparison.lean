import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainNormalizedGradient
import Papers.WP.Proof.Spectral.OriginalNeumannForm.WeakGradientLinear
import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalConvergence

/-! Compare the actual weak coordinate derivatives on compact interior pieces
with their normalized square integrals on the original fundamental piece. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

/-- Coordinate measure change also applies to arbitrary a.e. weak representatives. -/
theorem lintegral_planeCoordinates_ae (K : Set Plane) (hK : MeasurableSet K)
    (f : Plane → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict K)) (hKU : K ⊆ upperPlane) :
    (∫⁻ p in K, f p) = ∫⁻ z in planeCoordinates ⁻¹' K, heightSquared z * f (planeCoordinates z) := by
  let μ := (volume : Measure ℍ).withDensity heightSquared
  let E := planeCoordinates
  have h := measurePreserving_planeCoordinates
  have hK' : MeasurableSet (E ⁻¹' K) := h.measurable hK
  have hMap : Measure.map E (μ.restrict (E ⁻¹' K)) = volume.restrict K := by
    change Measure.map planeCoordinates (μ.restrict (planeCoordinates ⁻¹' K)) = _
    rw [← Measure.restrict_map h.measurable hK, h.map_eq, Measure.restrict_restrict hK,
      Set.inter_eq_left.mpr hKU]
  rw [← hMap] at hf ⊢
  rw [lintegral_map' hf h.measurable.aemeasurable]
  have hf' := hf.comp_aemeasurable h.measurable.aemeasurable
  change ∫⁻ z in E ⁻¹' K, (f ∘ E) z ∂μ = _
  change AEMeasurable (f ∘ E) (μ.restrict (E ⁻¹' K)) at hf'
  have hμ : μ.restrict (E ⁻¹' K) = ((volume : Measure ℍ).restrict (E ⁻¹' K)).withDensity heightSquared :=
    restrict_withDensity hK' _
  rw [hμ] at hf' ⊢
  exact lintegral_withDensity_eq_lintegral_mul₀' measurable_heightSquared.aemeasurable hf'

/-- The normalized two-component field is linear in the two original weak derivatives. -/
theorem normalizedWeakGradient_add (gx gy hx hy : Plane → ℂ) :
    normalizedWeakGradient (gx + hx) (gy + hy) = normalizedWeakGradient gx gy + normalizedWeakGradient hx hy := by
  funext z
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [normalizedWeakGradient, pair, smul_add]

theorem normalizedWeakGradient_smul (a : ℂ) (gx gy : Plane → ℂ) :
    normalizedWeakGradient (a • gx) (a • gy) = a • normalizedWeakGradient gx gy := by
  funext z
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [normalizedWeakGradient, pair, Complex.real_smul] <;> ring

theorem normalizedWeakGradient_sub (gx gy hx hy : Plane → ℂ) :
    normalizedWeakGradient (gx - hx) (gy - hy) = normalizedWeakGradient gx gy - normalizedWeakGradient hx hy := by
  have hNeg : normalizedWeakGradient (-hx) (-hy) = -normalizedWeakGradient hx hy := by
    simpa only [neg_one_smul] using normalizedWeakGradient_smul (-1 : ℂ) hx hy
  simp only [sub_eq_add_neg, normalizedWeakGradient_add, hNeg]

/-- Read one of the two literal original coordinate derivatives. -/
def domainGradientComponent (gx gy : Plane → ℂ) (j : Fin 2) : Plane → ℂ := ![gx,gy] j

theorem domainGradientComponent_normalized (gx gy : Plane → ℂ) (j : Fin 2) (z : ℍ) :
    planeGradientComponent (normalizedWeakGradient gx gy) j (planeCoordinates z) =
      domainGradientComponent gx gy j (planeCoordinates z) := by
  rw [planeGradientComponent_coordinates]
  fin_cases j <;> simp [normalizedWeakGradient, domainGradientComponent, z.im_ne_zero]

private theorem norm_domainGradientComponent_scaled (gx gy : Plane → ℂ) (j : Fin 2) (z : ℍ) :
    z.im ^ 2 * ‖domainGradientComponent gx gy j (planeCoordinates z)‖ ^ 2 =
      ‖normalizedWeakGradient gx gy z j‖ ^ 2 := by
  fin_cases j <;> simp [normalizedWeakGradient, domainGradientComponent, abs_of_pos z.im_pos] <;> ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem domainGradientComponent_aesm {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy) (j : Fin 2) :
    AEStronglyMeasurable (domainGradientComponent gx gy j) (volume.restrict (planeInterior C)) := by
  fin_cases j
  · exact h.2.1.aestronglyMeasurable
  · exact h.2.2.1.aestronglyMeasurable

set_option maxHeartbeats 900000 in
/-- Local Euclidean square estimates for the actual weak derivative come
from the original physical energy, uniformly on any fixed compact set. -/
theorem domainGradientComponent_compact_bound (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {K : Set Plane} (hK : IsCompact K) (hKI : K ⊆ planeInterior C) :
    ∃ N : ℕ, ∀ (u : Space Γ C → ℂ) (gx gy : Plane → ℂ) (j : Fin 2),
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy →
      (∫⁻ p in K, ENNReal.ofReal (‖domainGradientComponent gx gy j p‖ ^ 2)) ≤
        (N : ℝ≥0∞) * domainGradientEnergy Γ C gx gy := by
  let S := planeCoordinates ⁻¹' K
  have hKU : K ⊆ upperPlane := fun p hp => (hKI hp).choose
  have hS := isCompact_preimage_planeCoordinates hK hKU
  have hSI : S ⊆ interior C := by
    intro z hz
    obtain ⟨_,hz'⟩ := hKI hz
    exact hz'
  obtain ⟨N,hN⟩ := domain_normalized_gradient_compact_bound Γ C hInv hc hI hgeo hS
    (hSI.trans interior_subset)
  refine ⟨N, fun u gx gy j hw => ?_⟩
  have hM := (domainGradientComponent_aesm Γ C hI hw j).mono_measure
    (Measure.restrict_mono hKI le_rfl)
  have hMeas : AEMeasurable (fun p => ENNReal.ofReal (‖domainGradientComponent gx gy j p‖ ^ 2))
      (volume.restrict K) := (hM.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_planeCoordinates_ae K hK.measurableSet _ hMeas hKU]
  refine (lintegral_mono fun z => ?_).trans (hN u gx gy hw)
  rw [heightSquared, ← ENNReal.ofReal_mul (sq_nonneg z.im), norm_domainGradientComponent_scaled]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le _ _))

/-- Each original weak coordinate derivative is square-integrable on a compact interior set. -/
theorem domainGradientComponent_memLp_compact (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {K : Set Plane} (hK : IsCompact K) (hKI : K ⊆ planeInterior C)
    {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hE : domainGradientEnergy Γ C gx gy < ∞) (j : Fin 2) :
    MemLp (domainGradientComponent gx gy j) 2 (volume.restrict K) := by
  have hM := (domainGradientComponent_aesm Γ C hI hw j).mono_measure (Measure.restrict_mono hKI le_rfl)
  obtain ⟨N,hN⟩ := domainGradientComponent_compact_bound Γ C hI hInv hc hgeo hK hKI
  apply (memLp_two_iff_integrable_sq_norm hM).mpr
  refine ⟨hM.norm.pow 2, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => sq_nonneg (‖domainGradientComponent gx gy j p‖))).mpr ?_⟩
  exact (hN u gx gy j hw).trans_lt (ENNReal.mul_lt_top (by simp) hE)

end WP.V5.Spectral.OriginalNeumannForm
