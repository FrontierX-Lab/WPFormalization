import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropExtend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossLowerG
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselLinkCross

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

open WP.External WP.Analysis.DifferentialPolynomials

theorem lower_valid (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (hb : Valid P g) :
    CrossLower P Bessel.T g :=
  cross_lower_of_G P hg (fun i v hi hv ht => (extend_one P hg hb i v (by omega) hv ht).2)
    (fun i hi ht => Bessel.q_upper P hg hi ht (extend_one P hg hb) (extend_zero P hg hb))
    (Bessel.cross_upper P hg hb)

theorem valid_large (P : PsiTheory) (g : ℕ) (hg : 30 ≤ g)
    (prev : ∀ j, 2 ≤ j → j < g → Valid P j) : Valid P g := by
  apply prior_box P (by omega)
  intro i v hi hv ht hthin
  let m := 3 * g - 1 - (i + v)
  have he : i + v + m = 3 * g - 1 := by omega
  have he' : 3 * g - 2 - m = i + v - 1 := by omega
  have ha := Bessel.cross_lower P (g := g) (m := m) (by omega) (by omega)
    (by rw [he']; exact hthin)
  rw [he'] at ha
  have lo (j : ℕ) (hj : 1 ≤ j) (hl : j < g) : CrossLower P Bessel.T j := by
    rcases hj.eq_or_lt with rfl|hs
    · exact cross_genus_one P (Bessel.T_zero _) Bessel.T_one
    exact lower_valid P (by omega) (prev j hs hl)
  have h := cross_bound_from_lower P Bessel.model hg hi hv he lo ha
  rw [show (-0.10 : ℝ) = -(1 / 10) by norm_num, show (0.24 : ℝ) = 6 / 25 by norm_num]
  exact h

theorem original_of_finite_box
    (r : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (base : ∀ g, 2 ≤ g → g < 30 → Valid topologicalPsiTheory g) :
    ∀ Q : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} Q g) :=
  original_of_valid r (all_genera _ base (valid_large _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
