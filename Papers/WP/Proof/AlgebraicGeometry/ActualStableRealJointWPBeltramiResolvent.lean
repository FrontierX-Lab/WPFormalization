import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiParameter

/-! Local analytic Beltrami coefficients for a moving chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


def times : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  (ContinuousLinearMap.mul ℝ ℂ).holderL volume ∞ ∞ ∞

theorem resolve {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {t : X → ℂ}
    (ht : AnalyticAt ℝ t x) (hx : t x = 0) (U V : Coeff) :
    ∃ μ : X → Coeff, AnalyticAt ℝ μ x ∧ μ x = 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ᵐ z, μ y z * (1 + t y * U z) = t y * V z := by
  let M := fun y => times ((-t y) • U)
  have ha : AnalyticAt ℝ M x := (times.analyticAt _).comp (ht.neg.smul analyticAt_const)
  have hz : M x = 0 := by simp [M, hx]
  have hi := (analyticAt_inverse_one_sub ℝ (Coeff →L[ℝ] Coeff)).comp_of_eq ha hz
  let μ := fun y => (1 - M y)⁻¹ʳ (t y • V)
  refine ⟨μ, ?analytic, by simp [μ, hx], ?_⟩
  case analytic =>
    have hh : AnalyticAt ℝ (fun y => t y • (1 : Coeff →L[ℝ] Coeff)) x :=
      ht.smul analyticAt_const
    exact ((ContinuousLinearMap.apply ℝ Coeff V).analyticAt _).comp (hi.mul hh)
  have hk : ∀ᶠ y in 𝓝 x, ‖M y‖ < 1 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]))
  filter_upwards [hk] with y hy
  have he : μ y - M y (μ y) = t y • V := by
    change (1 - M y) ((1 - M y)⁻¹ʳ (t y • V)) = _
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hy),
      one_apply_eq_self]
  have hm : M y (μ y) =ᵐ[volume] fun z => ((-t y) • U : Coeff) z * μ y z :=
    (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r := ∞) _ _
  have h := Lp.coeFn_sub (μ y) (M y (μ y))
  rw [he] at h
  filter_upwards [hm, h, Lp.coeFn_smul (-t y) U, Lp.coeFn_smul (t y) V] with z h₁ h₂ h₃ h₄
  have h₂' : t y * V z = μ y z - M y (μ y) z := h₄.symm.trans h₂
  rw [h₂', h₁, h₃, Pi.smul_apply, smul_eq_mul]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
