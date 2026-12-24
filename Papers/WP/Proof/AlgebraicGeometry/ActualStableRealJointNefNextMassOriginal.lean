import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassFloor

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

/-- Only indices outside the automatically controlled genus range
need a separate estimate for the increase of the child coefficients. -/
def ResidualBounds (P : PsiTheory) (g : ℕ) : Prop :=
  let W := rawChild P g
  let d := 3 * g - 2
  let b := 2 * (d : ℝ) + 1
  ∀ i : ℕ, i + 6 ≤ d →
    if 0 < weightRise b i then
      ratioWeight b (i + 1) * W (i + 2) * W i ≤ ratioWeight b i * W (i + 1) ^ 2 ∧
      (g < i + 4 →
        (ratioWeight b i + weightRise b i ^ 2 / 4) * W i ≤ ratioWeight b i * W (i + 1))
    else W (i + 2) * W i ≤ W (i + 1) ^ 2

theorem raw_bounds_of_residual (P : PsiTheory) {g : ℕ} (h : ResidualBounds P g) :
    RawBounds P g := by
  intro i hi
  have hh := h i hi
  split_ifs at hh ⊢
  · refine ⟨hh.1, ?_⟩
    rcases lt_or_ge g (i + 4) with hg|hg
    · exact hh.2 hg
    exact early_floor P hg
  exact hh

theorem original_of_residual
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 4 ≤ g → ResidualBounds topologicalPsiTheory g) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) :=
  original_of_raw_bounds R (fun g hg => raw_bounds_of_residual _ (h g hg))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
