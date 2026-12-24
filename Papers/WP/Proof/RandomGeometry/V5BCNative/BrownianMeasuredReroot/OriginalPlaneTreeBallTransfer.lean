import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallExchange
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallTests

/-! Finite transfer from the head occupation tail to a uniform ball
probability for the original interpolated graph distance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

private theorem mapped_frequency {Y : Type*} [MeasurableSpace Y] {S : Set Y}
    (hS : MeasurableSet S) {m : ℕ} (f : PlaneLabelledTree m → Y) :
    ((uniformPlaneLabelledTree m).map f).toMeasure.real S =
      (∑ q, S.indicator (fun _ => (1 : ℝ)) (f q)) / Fintype.card (PlaneLabelledTree m) := by
  classical
  let _ : MeasurableSpace (PlaneLabelledTree m) := ⊤
  let _ : MeasurableSingletonClass (PlaneLabelledTree m) := ⟨fun _ => trivial⟩
  let _ : Nonempty (PlaneLabelledTree m) := ⟨(uniformPlaneLabelledTree m).support_nonempty.choose⟩
  have hf : Measurable f := measurable_of_countable _
  rw [measureReal_def, ← PMF.toMeasure_map f _ hf, Measure.map_apply hf hS]
  change ((PMF.uniformOfFintype (PlaneLabelledTree m)).toMeasure _).toReal = _
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hf hS),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_subtype]
  simp only [Set.indicator, Finset.sum_boole, mem_preimage]

private theorem bound_sums {m : ℕ} (hm : 0 < m) {v r R : ℝ} (hv : 2 ≤ v * m)
    (hr : 2 * (r + 9 * scale m) ≤ R) :
    v * (∑ q, (heavy r v).indicator (fun _ => (1 : ℝ)) (planeTriple hm q)) ≤
      3 * ∑ q, {z | v / 4 < lowTime R z}.indicator (fun _ => (1 : ℝ))
        (planeLabelPath hm (scale m) q) := by
  let g := fun q : PlaneLabelledTree m =>
    {z | v / 4 < lowTime R z}.indicator (fun _ => (1 : ℝ)) (planeLabelPath hm (scale m) q)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun q _ =>
    flag_mass hm q (v := v) hr
  rw [← Finset.sum_mul, ball_exchange hm R (flag m v)] at h₁
  have h₂ : (∑ q, flag m v (ballCount hm q none R)) ≤ ∑ q, g q :=
    Finset.sum_le_sum fun q _ => flag_minimum hm q hv
  have hn : 0 ≤ ∑ q, g q := Finset.sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hm' : ((m + 2 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show m + 2 ≤ 3 * m by omega)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right hm' hn)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m by positivity)
  unfold g at h₄
  linarith only [h₄]

theorem planeTripleLaw_heavy {n : ℕ} {v r R : ℝ} (hv : 0 < v)
    (hn : 2 ≤ v * (n + 1 : ℕ)) (hr : 2 * (r + 9 * scale (n + 1)) ≤ R) :
    (planeTripleLaw n : Measure Triple).real (heavy r v) ≤
      3 * (planeLabelPathLaw (scale (n + 1)) n : Measure C(I, ℝ)).real
        {z | v / 4 < lowTime R z} / v := by
  rw [le_div_iff₀' hv]
  let h := Nat.succ_pos n
  change v * ((uniformPlaneLabelledTree (n + 1)).map (planeTriple h)).toMeasure.real _ ≤
    3 * ((uniformPlaneLabelledTree (n + 1)).map
      (planeLabelPath h (scale (n + 1)))).toMeasure.real _
  rw [mapped_frequency (heavy_open _ hv.le).measurableSet,
    mapped_frequency (lowTime_open _ (by positivity)).measurableSet,
    ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound_sums h hn hr) (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
