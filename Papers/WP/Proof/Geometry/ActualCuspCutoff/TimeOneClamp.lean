import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneAverage

/-! Smoothing on the original quotient at time one, including the
threshold and the support estimate of the printed clamp. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel

theorem preserves_mass (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) :
    (∫⁻ q, ENNReal.ofReal (oldQuotientHeatOutput Γ transition f q) ∂OrbitSurface.area Γ) =
      ∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ := by
  obtain ⟨hp,ht,hm,hd,hs,hi⟩ := symmetric_transition
  exact old_quotient_heat_output_preserves_mass Γ transition hp ht density hm hd hs
    (fun g p q => hi g.val p q) f hf hr (quotient_lipschitz Γ f hf hr).continuous.measurable

theorem uniform_clamp (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2) :
    ∃ (R : ℝ) (M : NNReal), 0 < R ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (S : Set (OrbitSurface Γ)) (f : OrbitSurface Γ → ℝ),
        Measurable f → (∀ q, f q ∈ Icc (0 : ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
        let u := oldQuotientHeatOutput Γ transition f
        let φ := smoothingClamp α ∘ u
        (∀ q ∈ S, 1 - α ≤ u q) ∧ LipschitzWith M φ ∧
        (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        OrbitSurface.area Γ {q | φ q ≠ 0} ≤
          (ENNReal.ofReal α)⁻¹ * (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ) := by
  obtain ⟨R,hR,hT⟩ := old_quotient_heat_kernel_uniform transition
    (probability _) transport α hα₀
  refine ⟨R,smoothingClampLip α hα * lipschitzValue,hR,?_⟩
  intro Γ _ _ S f hf hr hBall u φ
  have hHigh (q : OrbitSurface Γ) (hq : q ∈ S) : 1 - α ≤ u q := by
    obtain ⟨hP,hTail⟩ := hT Γ q
    let _ := hP
    have h := heat_plateau_of_displacement (oldQuotientHeatKernel Γ transition q) (ball q R)
      measurableSet_ball α hα₀.le hTail.le f (hBall q hq)
    rw [← old_quotient_heat_output_eq Γ transition f hr q hP] at h
    by_contra! hBad
    exact h.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < 1 - α)).mpr hBad)
  have hl := quotient_lipschitz Γ f hf hr
  obtain ⟨hφ,hRange,hOne⟩ := smoothed_cutoff_plateau α hα hl S hHigh
  refine ⟨hHigh,hφ,hRange,hOne,?_⟩
  rw [← preserves_mass Γ f hf hr]
  exact smoothed_cutoff_support_area (OrbitSurface.area Γ) α hα₀ hα hl.continuous.measurable

end WP.V5.Spectral.PlanarCutoffs.TimeOne
