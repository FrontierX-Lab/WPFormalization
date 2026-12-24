import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowScore

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- The extra growth condition is linear and follows from the positive
insertion recursion for every one-point child row. -/
structure WindowShape (d n : ℕ) (W : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ n + 2, 0 < W i
  lc : ∀ i ≤ n, W (i + 2) * W i ≤ W (i + 1) ^ 2
  scaled : ∀ i ≤ n, 0 < weightRise (rowWeightBase d) i →
    rowScore (rowWeightBase d) W (i + 1) ≤ rowScore (rowWeightBase d) W i
  growth : Growth d n W

theorem window_score {d n i : ℕ} {U : ℕ → ℝ} {x : ℝ}
    (hu : WindowShape d n U) (hd : 10 ≤ d) (hn : n + 6 ≤ d) (hi : i ≤ n)
    (hb : 0 < weightRise (rowWeightBase d) i) (hx₁ : x < 1)
    (hx : x * U i ≤ priorRow U i) (hx₀ : i = 0 → x = 0) :
    let b := rowWeightBase d
    let K := rowScore b U i
    windowThreshold (ratioWeight b i) (weightRise b i) ≤
      (weightRise b i + 4) * (K + (1 - x) * K) := by
  let t := d - i - 3
  have he : d = t + i + 3 := by unfold t; omega
  have he' : (d : ℝ) = t + i + 3 := by exact_mod_cast he
  have he'' : (d : ℝ) - i - 3 = t := by linarith
  have hl : 0 ≤ priorRow U i := by
    unfold priorRow
    split
    · exact le_rfl
    exact (hu.pos _ (by omega)).le
  have hA : ratioWeight (rowWeightBase d) i =
      ((i : ℝ) + 1) * (2 * t + 7) := by
    unfold rowWeightBase ratioWeight
    rw [he']
    ring
  have hB : weightRise (rowWeightBase d) i =
      2 * (t : ℝ) + 3 - 2 * i := by
    unfold rowWeightBase weightRise
    rw [he']
    ring
  rw [hB] at hb
  have ht : i ≤ t + 1 := by
    have hh : (i : ℝ) < t + 2 := by linarith
    have hh' : i < t + 2 := by exact_mod_cast hh
    omega
  have hg := hu.growth i hi
  dsimp only at hg
  rw [he''] at hg
  dsimp only [rowScore]
  rw [hA, hB]
  exact window_floor ht (by omega) (hu.pos i (by omega)) hl hx₁.le hx hx₀ hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
