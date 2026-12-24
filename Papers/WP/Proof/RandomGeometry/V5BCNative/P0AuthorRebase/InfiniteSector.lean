import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.InfiniteHead

/-! The weighted head law on the full split domain, followed by restriction
to the two disjoint angular regions used for the recursion. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal

private def headDomain (θ : ℝ) : Set Angle :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ θ < z.1 + z.2 ∧ z.1 + z.2 < Real.pi}

private theorem measurable_headDomain (θ : ℝ) : MeasurableSet (headDomain θ) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)))

private theorem weighted_angle (θ : SpineType) {A : Trajectory → ℝ≥0∞} (hA : Measurable A)
    (b : Bool) :
    ENNReal.ofReal (H θ.val) * (∫⁻ z, angleTest A b z ∂splitAngleMeasure θ.val) =
      ∫⁻ z in headDomain θ.val, branchTest A b z := by
  have hd := SpineSizeBounds.measurable_orientedSplitDensity_fixed θ.val
  have hm := measurable_angleTest hA b
  rw [splitAngleMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hm,
    ← lintegral_const_mul _ (hd.mul hm), ← lintegral_indicator (measurable_headDomain θ.val)]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply]
  by_cases hz : z ∈ headDomain θ.val
  · rw [indicator_of_mem hz, branchTest_eq hA, ← mul_assoc]
    have hf : 0 < Fcrit z.1 := by
      rw [← legacy_F]
      exact WP.V5.BC.criticalF_pos _ ⟨hz.1, by linarith [hz.2.1,hz.2.2.2]⟩
    have ht := H_positive θ
    change 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ θ.val < z.1 + z.2 ∧ z.1 + z.2 < Real.pi at hz
    rw [orientedSplitDensity, ite_eq_left hz, ← ENNReal.ofReal_mul ht.le,
      show H θ.val * (Fcrit z.1 * H z.2 / H θ.val) = Fcrit z.1 * H z.2 by field_simp,
      ENNReal.ofReal_mul hf.le]
  · rw [indicator_of_notMem hz]
    change ¬ (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ θ.val < z.1 + z.2 ∧ z.1 + z.2 < Real.pi) at hz
    rw [orientedSplitDensity, ite_eq_right hz,
      ENNReal.ofReal_zero, zero_mul, mul_zero]

private theorem full_domain (θ : SpineType) {A : Trajectory → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ v, A v ∂infiniteLaw θ.val) =
      ∫⁻ z in headDomain θ.val, branchTest A false z + branchTest A true z := by
  rw [infinite_head θ hA, mul_add, weighted_angle θ hA false, weighted_angle θ hA true,
    lintegral_add_left (measurable_branchTest hA false)]

theorem sector_bound {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    {A : Trajectory → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ v, A v ∂infiniteLaw (Real.pi / 2)) +
      (∫⁻ z in sector θ (Real.pi / 2), branchTest A false z + branchTest A true z) ≤
        ∫⁻ v, A v ∂infiniteLaw θ := by
  have hp : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hd : Disjoint (headDomain (Real.pi / 2)) (sector θ (Real.pi / 2)) := by
    exact disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2.2.1.le) hv.2.2.2
  have hs : headDomain (Real.pi / 2) ∪ sector θ (Real.pi / 2) ⊆ headDomain θ := by
    rintro z (hz|hz)
    · exact ⟨hz.1,hz.2.1,hθ.2.trans hz.2.2.1,hz.2.2.2⟩
    · exact ⟨hz.1.le,hz.2.1.le,hz.2.2.1,hz.2.2.2.trans hp⟩
  rw [full_domain ⟨Real.pi / 2, by exact ⟨by positivity,hp⟩⟩ hA,
    full_domain ⟨θ,hθ.1,hθ.2.trans hp⟩ hA, ← lintegral_union (sector_open _ _).measurableSet hd]
  exact lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl

end WP.V5.Brownian.BC.P0AuthorRebase
