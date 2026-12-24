import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropMass

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

variable (P : PsiTheory) {g k m : ℕ}

theorem mass_fixed (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2) {j : ℕ} (hj : j ≤ m) :
    L P g (m - j) =
      (C₀) * ∑ i ∈ Finset.range (m + 1), cf i Bessel.A * Y P g (k + j) (i + 2) := by
  rw [mass_eq P hg (k := k + j) (by omega)]
  congr 1
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  rw [Y_vanish P (by simp only [Finset.mem_range] at hi; omega),mul_zero]

theorem pair_cut (he : k + m + 1 = 3 * g - 2) (i : ℕ) :
    pair P g k (i + 2) =
      ∑ j ∈ Finset.range (m + 1), cf j (K₀) * Y P g (k + j) (i + 2) := by
  change F g (fun a => Y P g a (i + 2)) k = _
  rw [F_cut (l := m) (by omega) (fun a => Y P g a (i + 2))
    (fun j hj => Y_vanish P (by omega))]
  simp only [Bessel.K_base]

theorem pair_mass (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2) :
    act (K₀) (L P g) m =
      (C₀) * ∑ i ∈ Finset.range (m + 1), cf i Bessel.A * pair P g k (i + 2) := by
  simp only [act,pair_cut P he,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mass_fixed P hg he (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
