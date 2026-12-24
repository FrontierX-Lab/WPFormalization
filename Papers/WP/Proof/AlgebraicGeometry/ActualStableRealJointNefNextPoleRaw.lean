import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPoleLimit

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def rawChild (P : PsiTheory) (g m : ℕ) :=
  normalizedChildren P g (3 * g - 2 - m) [] 0

theorem rawChild_pos (P : PsiTheory) {g m : ℕ} (hg : 2 ≤ g) (hm : m + 2 ≤ 3 * g - 2) :
    0 < rawChild P g m := by
  have hd : dimension g 1 = 3 * g - 2 := by unfold dimension; omega
  have h := scaledChild_pos P hg hm
  simp only [scaledChild, List.length_nil, zero_add, List.sum_nil, Nat.sub_zero,
    List.map_nil, hd] at h
  have h' := (lt_div_iff₀ (show 0 < (Real.pi ^ 2 / 2) ^ m by positivity)).mp h
  rw [zero_mul] at h'
  exact h'

theorem rawChild_row (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (m : ℕ) (hm : m ≤ 3 * g - 2) :
    poleRow (theta 0) (rawChild P g) m = normalized P g [3 * g - 2 - m] 0 := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hd : deficit g [3 * g - 2 - m] = m := by
    simp [deficit, dimension]; omega
  rw [normalized_positive_convolution P g (3 * g - 2 - m) [] 0
    (by simp [complexity]; omega) (by simp [dimension]) h₀, hd]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [rawChild, show 3 * g - 2 - (m - i) = 3 * g - 2 - m + i by omega]
  rfl

/-- Only the original child coefficients at three consecutive deficits occur. -/
def RawBounds (P : PsiTheory) (g : ℕ) : Prop :=
  let W := rawChild P g
  let d := 3 * g - 2
  let b := 2 * (d : ℝ) + 1
  ∀ i : ℕ, i + 6 ≤ d →
    if 0 < weightRise b i then
      ratioWeight b (i + 1) * W (i + 2) * W i ≤ ratioWeight b i * W (i + 1) ^ 2 ∧
      (ratioWeight b i + weightRise b i ^ 2 / 4) * W i ≤ ratioWeight b i * W (i + 1)
    else W (i + 2) * W i ≤ W (i + 1) ^ 2

theorem pole_from_raw (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (h : RawBounds P g) {n : ℕ} (hn : n + 6 ≤ 3 * g - 2) :
    PoleBounds (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) n (rawChild P g) := by
  let b := 2 * ((3 * g - 2 : ℕ) : ℝ) + 1
  have hp (i) (hi : i ≤ n + 2) := rawChild_pos P hg (m := i) (by omega)
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i hi
    by_cases he : 0 < weightRise b i
    · have hr := (ite_eq_left he).mp (h i (by omega))
      have hA : 0 < ratioWeight b (i + 1) := by
        rw [weightRise_eq]
        have ha : 0 < ratioWeight b i := by
          unfold weightRise at he
          exact mul_pos (by positivity) (by linarith)
        exact add_pos ha he
      apply (mul_le_mul_iff_right₀ hA).mp
      have ha : ratioWeight b i ≤ ratioWeight b (i + 1) := by rw [weightRise_eq]; linarith
      linear_combination hr.1 + rawChild P g (i + 1) ^ 2 * ha
    exact (ite_eq_right he).mp (h i (by omega))
  · intro i hi he
    have hr := (ite_eq_left he).mp (h i (by omega))
    apply (div_le_div_iff₀ (hp _ (by omega)) (hp _ (by omega))).mpr
    convert hr.1 using 1
    ring
  intro i hi he
  have hr := (ite_eq_left he).mp (h i (by omega))
  exact (le_div_iff₀ (hp _ (by omega))).mpr hr.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
