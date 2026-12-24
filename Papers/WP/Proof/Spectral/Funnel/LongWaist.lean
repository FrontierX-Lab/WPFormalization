import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Repetitions
import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Borel
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSpectralBottom
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The denominator-free oriented integral and actual spectral endpoint in
Lemma 15.2. Both use the original two-parabolic quotient at each positive waist. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelLongWaist

open MeasureTheory Set Filter Real
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.OrientedFunnel WP.Geometry.ActualOrientedPrimitive
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.HeckePoincareProof
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The original nested sum over oriented primitive classes and every
positive repetition, extended by zero away from positive waists. -/
def paperTailSeries (z s : ℝ) : ℝ :=
  if hs : 0 < s then
    ∑' a : Primitive (actualFunnelGroup ⟨s, hs⟩), ∑' n : ℕ,
      actualPaperTailTerm z ⟨s, hs⟩ (a, n)
  else 0

private def cancelOrbitalDenominator (z u : ℝ) : ℝ :=
  2 * sinh (u / 2) * exp (-z * u)

private theorem paper_tail_series_eq_orbital (z s : ℝ) :
    paperTailSeries z s = physicalOrientedOrbital (cancelOrbitalDenominator z) s := by
  by_cases hs : 0 < s
  · simp only [paperTailSeries, physicalOrientedOrbital, dite_eq_left hs]
    apply tsum_congr
    intro a
    apply tsum_congr
    intro n
    let x := length (actualFunnelGroup ⟨s, hs⟩) a
    let u := ((n : ℝ) + 1) * x
    have hx : 0 < x := length_pos _ a
    have hu : 0 < u := mul_pos (by positivity) hx
    have hden : 2 * sinh (u / 2) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (sinh_pos_iff.mpr (by positivity)).ne'
    simp only [actualPaperTailTerm, Nat.cast_add, Nat.cast_one]
    change x * exp (-z * u) = x * (2 * sinh (u / 2) * exp (-z * u)) / (2 * sinh (u / 2))
    apply (eq_div_iff hden).mpr
    ring
  · simp only [paperTailSeries, physicalOrientedOrbital, dite_eq_right hs]

/-- Waist-variable measurability of the denominator-free paper series
via the already verified same-class Borel orbital dictionary. -/
theorem paper_tail_series_measurable (z : ℝ) : Measurable (paperTailSeries z) := by
  rw [show paperTailSeries z = physicalOrientedOrbital (cancelOrbitalDenominator z) from
    funext (paper_tail_series_eq_orbital z)]
  apply real_orbital_measurable
  unfold cancelOrbitalDenominator
  fun_prop

/-- The exact long-waist integral in Lemma 15.2, with the physical
`sinh(s/2)` weight and no orbital denominator. The original double sum
is absolutely summable at every waist in each stated tail. -/
theorem paper_long_waist_integrable (z : ℝ) (hz : 1 / 2 < z) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      IntegrableOn (fun s : ℝ => sinh (s / 2) * paperTailSeries z s) (Ioi S) ∧
      ∀ s : Waist, S ≤ s.val → Summable (actualPaperTailTerm z s) := by
  obtain ⟨t, S₀, C, ht, _, hS₀, hC, hbound⟩ := actual_paper_repetition_uniform_tail z hz
  refine ⟨S₀, hS₀, ?_⟩
  intro S hS
  refine ⟨?_, fun s hs => (hbound s (hS.trans hs)).1⟩
  have hQ := (integrableOn_exp_mul_Ioi (a := 1 / 2 - t) (by linarith) S).const_mul C
  apply hQ.mono' ?_ ?_
  · exact ((measurable_id.div_const (2 : ℝ)).sinh.mul
      (paper_tail_series_measurable z)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : S < s := hs
    have hs₀ : 0 < s := hS₀.trans_le (hS.trans hs'.le)
    have hh := hbound ⟨s, hs₀⟩ (hS.trans hs'.le)
    have hseries : paperTailSeries z s =
        ∑' p : Primitive (actualFunnelGroup ⟨s, hs₀⟩) × ℕ,
          actualPaperTailTerm z ⟨s, hs₀⟩ p := by
      simpa only [paperTailSeries, dite_eq_left hs₀] using hh.1.tsum_prod.symm
    have hseries0 : 0 ≤ paperTailSeries z s := by
      rw [hseries]
      apply tsum_nonneg
      intro p
      exact mul_nonneg (length_pos _ p.1).le (exp_pos _).le
    have hw0 : 0 ≤ sinh (s / 2) := sinh_nonneg_iff.mpr (by positivity)
    have hw : sinh (s / 2) ≤ exp (s / 2) := by
      rw [sinh_eq]
      linarith [exp_pos (s / 2), exp_pos (-(s / 2))]
    change ‖sinh (s / 2) * paperTailSeries z s‖ ≤ C * exp ((1 / 2 - t) * s)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hseries0)]
    calc
      _ ≤ exp (s / 2) * paperTailSeries z s := mul_le_mul_of_nonneg_right hw hseries0
      _ ≤ exp (s / 2) * (C * exp (-t * s)) :=
        mul_le_mul_of_nonneg_left (hseries.trans_le hh.2) (exp_pos _).le
      _ = _ := by
        rw [show (1 / 2 - t) * s = s / 2 + (-t * s) by ring, exp_add]
        ring

/-- The actual family has its own proved free discrete action and
closed differential graph, so no model-spectral parameter is supplied. -/
theorem literalFunnelFamily : ActualFunnelFamily where
  discrete s := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
  free s := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  graph s := by
    let _ : DiscreteTopology (actualFunnelGroup s) :=
      twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
    let _ : IsCancelSMul (actualFunnelGroup s) ℍ :=
      twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    exact ActualOperator.closedDifferentialGraph_singleValued (actualFunnelGroup s)

private theorem waist_exponent_tendsto :
    Tendsto (fun s : ℝ => heckeExponent (2 * cosh (s / 4))) atTop (𝓝 (1 / 2 : ℝ)) :=
  hecke_exponent_estimates.2.2.2.2.1.comp HeckeScalarProof.waist_coordinate_tendsto_atTop

/-- The abscissa of the actual Poincaré series of the uniformizing
funnel group tends to one half, along its physical positive waists. -/
theorem actual_funnel_critical_exponent_tendsto :
    Tendsto (fun s : Waist => surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property))
      (comap (Subtype.val : Waist → ℝ) atTop) (𝓝 (1 / 2 : ℝ)) := by
  have h := waist_exponent_tendsto.comp
    (tendsto_comap : Tendsto (Subtype.val : Waist → ℝ) (comap Subtype.val atTop) atTop)
  exact h.congr (fun s => (actual_waist_surface_exponent s.val s.property).symm)

private theorem waist_model_energy_tendsto :
    Tendsto modelEnergy atTop (𝓝 (1 / 4 : ℝ)) := by
  have h := waist_exponent_tendsto.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub waist_exponent_tendsto)
  have he : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [he] at h
  exact h

/-- The spectral bottom of the same actual closed funnel Laplacian
tends to one quarter. -/
theorem actual_funnel_energy_tendsto :
    Tendsto (actualFunnelEnergy literalFunnelFamily)
      (comap (Subtype.val : Waist → ℝ) atTop) (𝓝 (1 / 4 : ℝ)) := by
  have h := waist_model_energy_tendsto.comp
    (tendsto_comap : Tendsto (Subtype.val : Waist → ℝ) (comap Subtype.val atTop) atTop)
  exact h.congr (fun s => (actual_funnel_spectral_bottom literalFunnelFamily s).symm)

/-- Lemma 15.2 with its original oriented integral and actual spectral
consequences, on the same literal funnel at every positive waist. -/
theorem actual_funnel_long_waist :
    (∀ z : ℝ, 1 / 2 < z → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      IntegrableOn (fun s : ℝ => sinh (s / 2) * paperTailSeries z s) (Ioi S)) ∧
    Tendsto (fun s : Waist => surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property))
      (comap (Subtype.val : Waist → ℝ) atTop) (𝓝 (1 / 2 : ℝ)) ∧
    (∀ t : ℝ, t < 1 / 4 → ∃ S : ℝ, 0 < S ∧ ∀ s : Waist, S < s.val →
      t < actualFunnelEnergy literalFunnelFamily s) := by
  refine ⟨?_, actual_funnel_critical_exponent_tendsto, ?_⟩
  · intro z hz
    obtain ⟨S₀, hS₀, h⟩ := paper_long_waist_integrable z hz
    exact ⟨S₀, hS₀, fun S hS => (h S hS).1⟩
  · intro t ht
    obtain ⟨S, hS⟩ := eventually_atTop.mp (waist_model_energy_tendsto.eventually (Ioi_mem_nhds ht))
    refine ⟨max S 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro s hs
    rw [actual_funnel_spectral_bottom]
    exact hS s.val ((le_max_left _ _).trans hs.le)

end WP.V5.Spectral.FunnelLongWaist
