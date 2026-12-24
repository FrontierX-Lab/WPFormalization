import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnRoot

/-! Critical size windows. The bound is simultaneous for every
starting vertex, every directed walk and every pair of its terminal
vertex's corners. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open _root_.Classical in
def repeatTrees (d z : ℤ) (m : ℕ) : Finset (PlaneLabelledTree m) :=
  Finset.univ.filter fun q =>
    ∃ hm : 0 < m, largeRepeat (originalPlaneLabelledTreeContour hm q).contour d z

def repeatPrice (N : ℕ) (d z : ℤ) : ℝ :=
  ∑ m ∈ window N, sizeMass m * treeFrequency (repeatTrees d z m)

variable {d : ℤ}

theorem repeatPrice_nonneg (N : ℕ) (d z : ℤ) : 0 ≤ repeatPrice N d z :=
  Finset.sum_nonneg fun m _ => by unfold sizeMass treeFrequency; positivity

theorem repeatPrice_bound (N : ℕ) (hd : 0 < d) (z : ℤ) :
    repeatPrice N d z ≤ 8 * (N : ℝ) ^ 4 * forkPrice d z := by
  classical
  have h (m : ℕ) (hm : m ∈ window N) (q : PlaneLabelledTree m) (hq : q ∈ repeatTrees d z m) :
      someTurn (forkEvent d z) (8 * N ^ 4) (originalPlaneSpatialTree q) := by
    obtain ⟨hm', ht⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨k, hk, hv⟩ := original_repeat_fork hd hm' q ht
    have := (Finset.mem_Ico.mp hm).2
    exact ⟨k, by omega, hv⟩
  rw [repeatPrice, tree_window _ _ _ h]
  exact (someTurn_fork hd z _ _).trans_eq (by push_cast; rfl)

theorem forkPrice_bound (hd : 0 < d) :
    forkPrice d d ≤ 4 * steepConstant * spineFactor (1 / 16) d / (d : ℝ) ^ 6 := by
  have h₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : hitMass d ≤ 4 / (d : ℝ) ^ 2 := by
    rw [hit_formula hd.le, sq]
    gcongr <;> linarith
  have h₂ : steep d ≤ spineFactor (1 / 16) d / d :=
    div_le_div_of_nonneg_left (factor_pos hd.le).le h₀ (by linarith)
  have h₃ := steepConstant_pos
  have h₄ := hit_nonneg d
  have h₅ := steep_pos hd.le
  have h₆ := factor_pos (p := 1 / 16) hd.le
  unfold forkPrice
  calc
    _ ≤ steepConstant * (4 / (d : ℝ) ^ 2) * (spineFactor (1 / 16) d / d) / d *
        (4 / (d : ℝ) ^ 2) / 4 := by gcongr
    _ = _ := by ring

theorem repeatPrice_scaled (N : ℕ) (hd : 0 < d) {L : ℝ}
    (h : (N : ℝ) ≤ L * d) :
    (N : ℝ) ^ 2 * repeatPrice N d d ≤ 32 * steepConstant * L ^ 6 * spineFactor (1 / 16) d := by
  have h₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ := steepConstant_pos
  have h₂ := factor_pos (p := 1 / 16) hd.le
  have h₃ := (repeatPrice_nonneg N d d).trans (repeatPrice_bound N hd d)
  refine (mul_le_mul_of_nonneg_left (repeatPrice_bound N hd d) (sq_nonneg _)).trans ?_
  calc
    _ ≤ (L * d) ^ 2 * (8 * (L * d) ^ 4 *
        (4 * steepConstant * spineFactor (1 / 16) d / (d : ℝ) ^ 6)) := by
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h _)
        (mul_le_mul_of_nonneg_left (forkPrice_bound hd) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) h 4) (by norm_num)) (by positivity))) h₃
        (by positivity)
    _ = _ := by field_simp; ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
