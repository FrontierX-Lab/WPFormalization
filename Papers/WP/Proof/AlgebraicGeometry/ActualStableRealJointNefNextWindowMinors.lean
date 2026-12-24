import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowLimit

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- One local determinant per index of the lower-complexity row.
Its coefficient is the larger of the ordinary and mixed-intersection weights. -/
def ChildMinors (P : PsiTheory) (g : ℕ) : Prop :=
  let d := 3 * g - 2
  let W := rawChild P g
  let A := ratioWeight (rowWeightBase d)
  ∀ i : ℕ, i + 6 ≤ d →
    max (A i) (A (i + 1)) * W (i + 2) * W i ≤ A i * W (i + 1) ^ 2

theorem window_from_child_minors (P : PsiTheory) {g n : ℕ} (hg : 4 ≤ g)
    (h : ChildMinors P g) (hn : n + 6 ≤ 3 * g - 2) :
    WindowShape (3 * g - 2) n (rawChild P g) := by
  let b := rowWeightBase (3 * g - 2)
  let A := ratioWeight b
  let W := rawChild P g
  have hp (i) (hi : i ≤ n + 2) : 0 < W i := rawChild_pos P (by omega) (by omega)
  have he (i) (hi : i ≤ n) (x : ℝ) (hx : x ≤ max (A i) (A (i + 1))) :
      x * W (i + 2) * W i ≤ A i * W (i + 1) ^ 2 := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (hp _ (by omega)).le)
      (hp _ (by omega)).le).trans (h i (by omega))
  refine ⟨hp, ?_, ?_, raw_growth P hg hn⟩
  · intro i hi
    have ha : 0 < A i := by
      have hh : (i : ℝ) ≤ ((3 * g - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show i ≤ 3 * g - 2 by omega)
      exact mul_pos (by positivity) (by unfold b rowWeightBase; linarith)
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [← mul_assoc]
    exact he i hi _ (le_max_left _ _)
  intro i hi _
  apply (div_le_div_iff₀ (hp _ (by omega)) (hp _ (by omega))).mpr
  rw [mul_assoc (ratioWeight _ i), ← sq]
  exact he i hi _ (le_max_right _ _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
