import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowHead
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowParameters
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadLimit

/-! The exact normalized snake head has an exponentially decaying low-level
occupation tail. It suffices to bound arbitrarily large sizes, as the whole
sequence of original interpolated heads has the same weak limit. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

theorem transfer_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μ : ProbabilityMeasure X} {p : ℕ → ProbabilityMeasure X}
    (h : Tendsto p atTop (𝓝 μ)) {S : Set X} (hs : IsOpen S)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∃ᶠ n in atTop, (p n : Measure X).real S ≤ c) :
    (μ : Measure X).real S ≤ c := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hs).trans ?_
  exact liminf_le_of_frequently_le' (hf.mono fun n hn =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr hn)

theorem unitHeadLaw_lowTime {L J : ℕ} (hL : 0 < L) (hJ : 0 < J) :
    (unitHeadLaw : Measure C(I, ℝ)).real
      {z | (J : ℝ) / L ^ 4 < lowTime (1 / (2 * (L : ℝ))) z} ≤
        48 * (L : ℝ) ^ 2 / (factor ^ J - 1) := by
  have hA : 0 < factor ^ J - 1 := sub_pos.mpr (one_lt_pow₀ factor_gt hJ.ne')
  apply transfer_open original_planeLabelPathLaw_limit (lowTime_open _ (by positivity))
    (by positivity)
  rw [frequently_atTop]
  intro m
  let k := m + 1
  have hk : 0 < k := Nat.succ_pos _
  have hK := Nat.mul_pos hL hk
  obtain ⟨n, hn, htail⟩ := window_tail hK (3 * k) (J * k ^ 4)
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hL).trans
    ((Nat.le_self_pow (by decide : 4 ≠ 0) (L * k)).trans (Finset.mem_Ico.mp hn).1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n, by unfold k at hkn; omega, ?_⟩
    refine (lowTime_finite (by positivity) (level_ok hL hn J) (radius_ok hL hk hn)).trans ?_
    rw [le_div_iff₀' hA]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (factor_le hk J) _)
      (show 0 ≤ frequency (3 * k) (J * k ^ 4) (n + 1) by unfold frequency; positivity)).trans
        (htail.trans (cost_ok L k))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
