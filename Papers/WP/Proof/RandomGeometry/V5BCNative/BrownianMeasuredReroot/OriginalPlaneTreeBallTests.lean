import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallMinimum

/-! A large ball provides many possible new roots for another large ball. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

abbrev Triple := (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)

def heavy (r v : ℝ) : Set Triple :=
  {w | ∃ x : I, v < (volume : Measure I).real {y | w.2 (x, y) < r}}

theorem heavy_open (r : ℝ) {v : ℝ} (hv : 0 ≤ v) : IsOpen (heavy r v) := by
  have he : heavy r v = ⋃ x : I, {w : Triple |
      v < (volume : Measure I).real {y | w.2 (x, y) < r}} := by
    ext w
    simp [heavy]
  rw [he]
  apply isOpen_iUnion
  intro x
  apply open_mass_gt (U := {q : Triple × I | q.1.2 (x, q.2) < r}) _ hv
  exact isOpen_lt (by fun_prop) continuous_const

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) {r R v : ℝ}

def flag (m : ℕ) (v : ℝ) (n : ℕ) : ℝ := if v * m < n then 1 else 0

theorem flag_mass (hr : 2 * (r + 9 * scale m) ≤ R) :
    ((heavy r v).indicator (fun _ => (1 : ℝ)) (planeTriple hm q)) * (v * m) ≤
      ∑ i, flag m v (ballCount hm q (pointIndexEquiv hm q i) R) := by
  by_cases h : planeTriple hm q ∈ heavy r v
  · rw [indicator_of_mem h, one_mul]
    obtain ⟨s, hs⟩ := h
    let x := some ((originalPlaneLabelledTreeContour hm q).contour.corner (slot m s).val)
    let H := r + 9 * scale m
    have hc : v * m < ballCount hm q x H :=
      (lt_div_iff₀ (by positivity)).mp (hs.trans_le (mass_le_ballCount hm q s r))
    apply hc.le.trans
    rw [ballCount, ballSet, ← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i _
    split
    · next hi =>
      have hsub : ballSet hm q x H ⊆ ballSet hm q (pointIndexEquiv hm q i) R := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hj' := (Finset.mem_filter.mp hj).2
        have hi' : pointDist hm q (pointIndexEquiv hm q i) x < H :=
          (pointDist_comm hm q _ _).trans_lt hi
        apply (pointDist_triangle _ _ _ x _).trans_lt
        exact (add_lt_add hi' hj').trans_le (by rw [← two_mul]; exact hr)
      have hb : (ballCount hm q x H : ℝ) ≤ ballCount hm q (pointIndexEquiv hm q i) R :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact (ite_eq_left (hc.trans_le hb)).symm.le
    · unfold flag; split <;> norm_num
  · rw [indicator_of_notMem h, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by unfold flag; split <;> norm_num

theorem flag_minimum (hv : 2 ≤ v * m) :
    flag m v (ballCount hm q none R) ≤
      {z | v / 4 < lowTime R z}.indicator (fun _ => (1 : ℝ))
        (planeLabelPath hm (scale m) q) := by
  unfold flag
  split
  · next h =>
    have ht : v / 4 < lowTime R (planeLabelPath hm (scale m) q) := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ m by positivity)
      linarith only [h, hv, ballCount_minimum hm q R]
    rw [indicator_of_mem (show planeLabelPath hm (scale m) q ∈ {z | v / 4 < lowTime R z}
      from ht)]
  · exact indicator_nonneg (fun _ _ => zero_le_one) _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
