import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopDiscriminant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopKMZ

/-! Strict Teissier at the two symmetric endpoints of every given one-point realization. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

universe u
variable {P} (R : IntersectionRealization.{u} P) (g : ℕ)
local notation "κ" => DMClasses.kappa₁ (R.classes g 1)
local notation "ψ" => DMClasses.psi (R.classes g 1) 0
local notation "I" => DMClasses.integral (R.classes g 1)
local notation "d" => dimension g 1

theorem gap (hg : 2 ≤ g) :
    I (κ * ψ ^ (d - 1)) ^ 2 - I (κ ^ 2 * ψ ^ (d - 2)) * I (ψ ^ d) =
      (192 * ((g : ℝ) - 2) ^ 3 + 912 * ((g : ℝ) - 2) ^ 2 +
        1567 * ((g : ℝ) - 2) + 1022) / 175 * I (ψ ^ d) ^ 2 := by
  rw [show d = 3 * g - 2 by unfold dimension; omega,
    show 3 * g - 2 - 1 = 3 * g - 3 by omega,
    show 3 * g - 2 - 2 = 3 * g - 4 by omega,
    psi_top R g hg, with_one R g hg, with_two R g hg]
  exact top_discriminant P g hg

theorem strict (hg : 2 ≤ g) :
    I (κ ^ 2 * ψ ^ (d - 2)) * I (ψ ^ d) < I (κ * ψ ^ (d - 1)) ^ 2 := by
  rw [show d = 3 * g - 2 by unfold dimension; omega,
    show 3 * g - 2 - 1 = 3 * g - 3 by omega,
    show 3 * g - 2 - 2 = 3 * g - 4 by omega,
    psi_top R g hg, with_one R g hg, with_two R g hg]
  exact strict_top P g hg

theorem kappa_psi (hg : 2 ≤ g) :
    let k := d - 1
    I (κ ^ (d - (k - 1)) * ψ ^ (k - 1)) *
      I (κ ^ (d - (k + 1)) * ψ ^ (k + 1)) < I (κ ^ (d - k) * ψ ^ k) ^ 2 := by
  dsimp only
  have hd : 2 ≤ d := by unfold dimension; omega
  rw [show d - 1 - 1 = d - 2 by omega, show d - (d - 2) = 2 by omega,
    show d - 1 + 1 = d by omega, Nat.sub_self, pow_zero, one_mul,
    show d - (d - 1) = 1 by omega, pow_one]
  exact strict R g hg

theorem psi_kappa (hg : 2 ≤ g) :
    let k := 1
    I (ψ ^ (d - (k - 1)) * κ ^ (k - 1)) *
      I (ψ ^ (d - (k + 1)) * κ ^ (k + 1)) < I (ψ ^ (d - k) * κ ^ k) ^ 2 := by
  dsimp only
  rw [Nat.sub_zero, pow_zero, mul_one, pow_one, mul_comm (ψ ^ (d - 1)),
    mul_comm (ψ ^ (d - 2)), mul_comm]
  exact strict R g hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
