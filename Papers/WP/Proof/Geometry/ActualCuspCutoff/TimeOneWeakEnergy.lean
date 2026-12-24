import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneDifference
import Papers.WP.Proof.Geometry.CuspOpeningOldLipschitz

/-! The original Dirichlet form of the genuine time-one projected average. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem threshold_derivative {f : OrbitSurface Γ → ℝ} (hf : Measurable f)
    (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ (fun q => (f q : ℂ)) gx gy)
    {θ : ℝ → ℝ} {K : NNReal} (hθ : LipschitzWith K θ)
    (p : ℍ) (hm : moment gx gy p ≠ ⊤) {v : Plane} (hv : basisDirection v) :
    let φ := θ ∘ oldQuotientHeatOutput Γ transition f
    ‖lineDeriv ℝ (originalRealLift Γ φ) (planeCoordinates p) v‖ ≤
      K * (differenceConstant / p.im * Real.sqrt (moment gx gy p).toReal) := by
  intro φ
  have hreal := realLift_weak Γ h
  have he : originalRealLift Γ f ∘ planeCoordinates = f ∘ OrbitSurface.projection Γ :=
    funext (realLift_at Γ f)
  have hmeas : Measurable (originalRealLift Γ f ∘ planeCoordinates) := by
    rw [he]
    exact hf.comp (OrbitSurface.measurable_projection Γ)
  have hrange : ∀ q, originalRealLift Γ f (planeCoordinates q) ∈ Icc (0 : ℝ) 1 := by
    intro q
    rw [realLift_at]
    exact hr _
  have := differenceConstant_pos
  refine line_norm_of_differences _ _ _ _ (by positivity) ?_
  filter_upwards [average_difference hreal hmeas hrange p hm hv] with t ht
  obtain ⟨z,hz,hbound⟩ := ht
  rw [he] at hbound
  rw [← hz,realLift_at,realLift_at]
  dsimp only [φ,Function.comp_apply]
  rw [output_lift Γ f hf hr z,output_lift Γ f hf hr p, mul_assoc (K : ℝ)]
  exact (hθ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hbound K.2)

def cost (K : NNReal) : ℝ := 2 * ((K : ℝ) * differenceConstant) ^ 2

theorem cost_nonneg (K : NNReal) : 0 ≤ cost K := by
  unfold cost
  positivity

theorem threshold_weak_energy {f : OrbitSurface Γ → ℝ} (hf : Measurable f)
    (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ (fun q => (f q : ℂ)) gx gy)
    {θ : ℝ → ℝ} {K : NNReal} (hθ : LipschitzWith K θ) (hK : 0 < K) :
    let φ := θ ∘ oldQuotientHeatOutput Γ transition f
    weakEnergy Γ (fun q => (φ q : ℂ)) ≤
      ENNReal.ofReal (cost K) * weakEnergy Γ (fun q => (f q : ℂ)) := by
  intro φ
  have hh := WP.V5.CuspOpening.old_opening_plane_lift_weak_gradient Γ
    (hθ.comp (quotient_lipschitz Γ f hf hr))
  rw [weakEnergy_eq_gradientEnergy Γ hh,← tail_mass_weak_gradient Γ h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [gradientEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine lintegral_mono fun p => ?_
  let D := lineDeriv ℝ (originalRealLift Γ φ) (planeCoordinates p)
  change ENNReal.ofReal (p.im ^ 2 * ((D (1,0)) ^ 2 + (D (0,1)) ^ 2)) ≤
    ENNReal.ofReal (cost K) * moment gx gy p
  have hK' : 0 < (K : ℝ) := hK
  have hc := differenceConstant_pos
  by_cases hm : moment gx gy p = ⊤
  · have hp : 0 < cost K := by unfold cost; positivity
    rw [hm,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  let B := (K : ℝ) * (differenceConstant / p.im * Real.sqrt (moment gx gy p).toReal)
  have hd (v : Plane) (hv : basisDirection v) : (D v) ^ 2 ≤ B ^ 2 := by
    have hb : ‖D v‖ ≤ B := threshold_derivative Γ hf hr h hθ p hm hv
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have he : p.im ^ 2 * (B ^ 2 + B ^ 2) = cost K * (moment gx gy p).toReal := by
    unfold B cost
    rw [← two_mul,mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    have := p.im_pos
    field_simp
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add
    (hd (1,0) (Or.inl rfl)) (hd (0,1) (Or.inr rfl))) (sq_nonneg p.im))).trans_eq ?_
  rw [he,ENNReal.ofReal_mul (cost_nonneg K),ENNReal.ofReal_toReal hm]

end WP.V5.Spectral.PlanarCutoffs.TimeOne
