import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextUniform

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- At a given index the lower estimate is a scaled minor. The upper estimate
is needed only while the adjacent factorial weights are increasing. -/
def ChildEstimates (P : PsiTheory) (g : ℕ) : Prop :=
  let d := 3 * g - 2
  let b := 2 * (d : ℝ) + 1
  let D := childDifference P g
  ∀ m < d,
    let v := if m = 0 then 0 else D (m - 1)
    let a := ratioWeight b (m - 1)
    max a (ratioWeight b m) * (v * D (m + 1)) ≤ a * D m ^ 2 ∧
      (0 < b - 4 * ((m : ℝ) + 1) →
        b * (D m ^ 2 - v * D (m + 1)) ≤ 4 * (D m * D (m + 1)))

theorem bounds_of_estimates (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (h : ChildEstimates P g) :
    DifferenceBounds (2 * ((3 * g - 2 : ℕ) : ℝ) + 1)
      (3 * g - 2) (childDifference P g) := by
  let d := 3 * g - 2
  let b := 2 * (d : ℝ) + 1
  let D := childDifference P g
  let v := fun m => if m = 0 then 0 else D (m - 1)
  have hp (m : ℕ) (hm : m ≤ d) : 0 < D m := childDifference_pos P hg m hm
  have hv (m : ℕ) (hm : m < d) : 0 ≤ v m := by
    unfold v
    split
    · exact le_rfl
    exact (hp _ (by omega)).le
  have ha (m : ℕ) (hm : m < d) : 0 < ratioWeight b (m - 1) := by
    have hh : ((m - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : m - 1 < d)
    exact mul_pos (by positivity) (by unfold b; linarith)
  have he (m) : (if m = 0 then 0 else D (m - 1) / D m) = v m / D m := by
    unfold v
    split <;> simp
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro m hm
    rw [he]
    apply (div_le_div_iff₀ (hp m hm.le) (hp (m + 1) hm)).mpr
    rw [← sq]
    apply (mul_le_mul_iff_right₀ (ha m hm)).mp
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (hv m hm) (hp (m + 1) hm).le)).trans (h m hm).1
  · intro m hm hstep
    rw [he]
    have hx := hp m hm.le
    have hy := hp (m + 1) hm
    change b * (D m / D (m + 1) - v m / D m) ≤ 4
    field_simp
    convert (h m hm).2 hstep using 1 <;> ring
  intro m hm
  apply (div_le_div_iff₀ (hp (m + 1) hm.le) (hp m (by omega))).mpr
  have ht := (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (hv (m + 1) hm) (hp (m + 2) hm).le)).trans (h (m + 1) hm).1
  change ratioWeight b (m + 1) * D (m + 2) * D m ≤ ratioWeight b m * D (m + 1) * D (m + 1)
  change ratioWeight b (m + 1) * (v (m + 1) * D (m + 2)) ≤
    ratioWeight b (m + 1 - 1) * D (m + 1) ^ 2 at ht
  simp only [v, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at ht
  convert ht using 1 <;> ring

open WP.External WP.Analysis.DifferentialPolynomials

theorem original_of_child_estimates
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 3 ≤ g → ChildEstimates topologicalPsiTheory g) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) :=
  original_of_child_bounds R (fun g hg =>
    bounds_of_estimates topologicalPsiTheory (by omega) (h g hg))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
