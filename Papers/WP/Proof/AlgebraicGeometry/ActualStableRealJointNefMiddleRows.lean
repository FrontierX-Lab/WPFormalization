import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG8
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPrependRow

/-! Combine the verified rows with the ordered indices in the middle range. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

theorem valid_through_eight (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) (ht : g < 9) :
    Valid P g := by
  interval_cases g
  · exact two_valid P
  · exact three_valid P
  · exact four_valid P
  · exact five_valid P
  · exact genus6_valid P
  · exact genus7_valid P
  · exact genus8_valid P

def MiddleRows (P : PsiTheory) (m : ℕ) : Prop :=
  ∀ g, m ≤ g → g < 24 → ∀ i v, 2 ≤ i → i ≤ v → i + v ≤ 3 * g - 1 →
    -0.10 * Progression.W P g (i + v - 1) ≤ Progression.G P g i v ∧
      Progression.G P g i v ≤ 0.24 * Progression.W P g (i + v - 1)

theorem valid_middle {P : PsiTheory} (u : MiddleRows P 9) (g : ℕ) (hg : 2 ≤ g) (ht : g < 24) :
    Valid P g := by
  rcases lt_or_ge g 9 with hl|hu
  · exact valid_through_eight P g hg hl
  unfold Valid upper
  rw [ite_eq_right (by omega : g ≠ 2)]
  intro i v hi hv he
  rcases le_total i v with h|h
  · exact u g hu ht i v hi h he
  rw [G_symm, add_comm i v]
  exact u g hu ht v i hv h (by omega)

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
