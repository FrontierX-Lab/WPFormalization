import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiBeurling
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Analytic.Constructions

/-! Real analytic variation of normalized weak solutions for compactly supported coefficients. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Ring InnerProductSpace
namespace WP.Analysis.PlanarRegularity.Beltrami

abbrev Coeff := Lp ℂ ∞ (volume : Measure ℂ)
abbrev Operator := Plane →L[ℝ] Plane

def multiply : Coeff →L[ℝ] Operator :=
  (ContinuousLinearMap.mul ℝ ℂ).holderL volume ∞ 2 2

theorem multiply_ae (μ : Coeff) (p : Plane) :
    multiply μ p =ᵐ[volume] fun z => μ z * p z :=
  (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r := 2) μ p

def B : Operator := beurling.toContinuousLinearMap.restrictScalars ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {μ : E → Coeff} {p q : E → Plane}

theorem variation (h : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (r : Plane)
    (hw : ∀ᶠ y in 𝓝 x, ∀ u : Test, ⟪hol u, p y⟫_ℂ = ⟪anti u, q y⟫_ℂ)
    (he : ∀ᶠ y in 𝓝 x, ∀ᵐ z, q y z = μ y z * (r z + p y z)) :
    AnalyticAt ℝ p x ∧ AnalyticAt ℝ q x := by
  let M := fun y => multiply (μ y)
  have ha : AnalyticAt ℝ M x := (multiply.analyticAt _).comp h
  have hb : AnalyticAt ℝ (fun y => M y * B) x := ha.mul analyticAt_const
  have hz : M x * B = 0 := by simp [M, h₀]
  have hi := (analyticAt_inverse_one_sub ℝ Operator).comp_of_eq hb hz
  have ht : ∀ᶠ y in 𝓝 x, ‖M y * B‖ < 1 :=
    hb.continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]))
  have hk : AnalyticAt ℝ q x := by
    apply (((ContinuousLinearMap.apply ℝ Plane r).analyticAt _).comp (hi.mul ha)).congr
    filter_upwards [hw, he, ht] with y hy hy' hlt
    have hp : p y = B (q y) := (beurling_iff _ _).mpr hy
    have hd : q y = M y (r + p y) := by
      apply Lp.ext
      filter_upwards [hy', multiply_ae (μ y) (r + p y), Lp.coeFn_add r (p y)]
        with z hq hm hs
      exact hq.trans ((congrArg (fun a => μ y z * a) hs.symm).trans hm.symm)
    rw [hp, map_add] at hd
    have heq : M y r = (1 - M y * B) (q y) := by
      rw [sub_apply, one_apply_eq_self,
        mul_apply_eq_comp]
      exact (eq_sub_iff_add_eq).mpr hd.symm
    change ((1 - M y * B)⁻¹ʳ * M y) r = q y
    rw [mul_apply_eq_comp, heq, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hlt), one_apply_eq_self]
  refine ⟨((B.analyticAt _).comp hk).congr ?_, hk⟩
  filter_upwards [hw] with y hy using ((beurling_iff _ _).mpr hy).symm

theorem normalized (h : AnalyticAt ℝ μ x) (h₀ : μ x = 0) {K : Set ℂ} (hc : IsCompact K)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∉ K → μ y z = 0)
    (hw : ∀ᶠ y in 𝓝 x, ∀ u : Test, ⟪hol u, p y⟫_ℂ = ⟪anti u, q y⟫_ℂ)
    (he : ∀ᶠ y in 𝓝 x, ∀ᵐ z, q y z = μ y z * (2 + p y z)) :
    AnalyticAt ℝ p x ∧ AnalyticAt ℝ q x := by
  let r : Plane := indicatorConstLp 2 hc.measurableSet hc.measure_lt_top.ne (2 : ℂ)
  refine variation h h₀ r hw ?_
  filter_upwards [hs, he] with y hy hy'
  have hr : r =ᵐ[volume] K.indicator (fun _ => (2 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [hr, hy, hy'] with z hz hk hq
  rw [hq, hz]
  by_cases hmem : z ∈ K
  · rw [indicator_of_mem hmem]
  rw [hk hmem, zero_mul, zero_mul]

end WP.Analysis.PlanarRegularity.Beltrami
