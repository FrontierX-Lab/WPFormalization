import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakMoving

/-! Testing the horizontal density against arbitrary continuous weights inside the strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {N : ℕ} {μ F : Fin N → RealModel d → ℝ} {r s t : ℝ} {p : ℝ → ℝ}


def stripMass (r : ℝ) (μ F : Fin N → E → ℝ) :=
  ∑ k, ∫ y, deriv (rise (r / 8)) (μ k y) * F k y

private theorem test_primitive {f : ℝ → ℝ} (hr : 0 < r) (hf : Continuous f)
    (hs : OnStrip r f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ OnStrip r g ∧
      ∀ z, deriv g z = f z - (∫ t, f t) * deriv (rise (r / 8)) z := by
  obtain ⟨u,v,hu,hv,hs⟩ := hs
  let H (z : ℝ) := ∫ t in u..z, f t
  have h (z : ℝ) : HasDerivAt H (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hc : ContDiff ℝ 1 H := by
    refine contDiff_one_iff_deriv.mpr ⟨fun z => (h z).differentiableAt,?_⟩
    rwa [show deriv H = f from funext fun z => (h z).deriv]
  let b := r / 8
  have hb : 0 < b := by unfold b; positivity
  have h₂ : 2 * b < r := by unfold b; linarith
  refine ⟨fun z => H z - (∫ t, f t) * rise b z,
    hc.sub (contDiff_const.mul (rise_smooth b)),
    ⟨min u b,max v (2*b),lt_min hu hb,max_lt hv h₂,?_⟩,?_⟩
  · intro z hz
    dsimp only
    rcases le_or_gt z (min u b) with hlo|hlo
    · obtain ⟨hl,hl'⟩ := le_min_iff.mp hlo
      have h₀ : H z = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with t ht
        rw [uIoc_of_ge hl] at ht
        exact hs _ fun ht' => ht.2.not_gt ht'.1
      rw [h₀,rise_left hb hl',mul_zero,sub_zero]
    have hh : max v (2*b) ≤ z := le_of_not_gt fun hh => hz ⟨hlo,hh⟩
    obtain ⟨hu',hb'⟩ := max_le_iff.mp hh
    have hh' : H z = ∫ t, f t := by
      apply intervalIntegral.integral_eq_integral_of_support_subset
      intro t ht
      have hmem : t ∈ Ioo u v := Classical.byContradiction fun hn => ht (hs _ hn)
      exact ⟨hmem.1,hmem.2.le.trans hu'⟩
    rw [hh',rise_right hb hb',mul_one,sub_self]
  intro z
  exact ((h z).sub ((((rise_smooth b).differentiable one_ne_zero z).hasDerivAt).const_mul
    (∫ t, f t))).deriv

theorem NullDerivative.strip_integral (h : NullDerivative r μ F) (hm : ∀ k, Measurable (μ k))
    (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f) (hs : OnStrip r f) :
    (∀ k, Integrable (fun y => f (μ k y) * F k y)) ∧
    (∑ k, ∫ y, f (μ k y) * F k y) = (∫ t, f t) * stripMass r μ F := by
  obtain ⟨g,hg,hg',he⟩ := test_primitive hr hf hs
  obtain ⟨hi,hz⟩ := h g hg hg'
  have hq := h.reference hm (show 0 < r / 8 by positivity) (by linarith)
  let c := ∫ t, f t
  have h₁ (k) := (hq k).const_mul c
  have h₂ (k) : Integrable (fun y => f (μ k y) * F k y) := by
    refine ((hi k).add (h₁ k)).congr ?_
    filter_upwards with y
    rw [Pi.add_apply,he,sub_mul,mul_assoc c,sub_add_cancel]
  refine ⟨h₂,?_⟩
  rw [stripMass,← sub_eq_zero,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul,← integral_sub (h₂ k) (h₁ k)]
  apply integral_congr_ae
  filter_upwards with y
  rw [he,sub_mul,mul_assoc c]

theorem NullDerivative.strip_test (h : NullDerivative r μ F) (hm : ∀ k, Measurable (μ k))
    (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f) (hs : OnStrip r f) (hu : (∫ t, f t) = 1) :
    (∀ k, Integrable (fun y => f (μ k y) * F k y)) ∧
    (∑ k, ∫ y, f (μ k y) * F k y) = stripMass r μ F := by
  simpa only [hu,one_mul] using h.strip_integral hm hr hf hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
