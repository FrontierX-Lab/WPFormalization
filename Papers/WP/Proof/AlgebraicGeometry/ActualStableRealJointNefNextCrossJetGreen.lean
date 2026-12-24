import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVEndpoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossJets

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

theorem cross_projected_green (hg : 1 ≤ g) {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (he : k + l = N) :
    let w := crossGreen k l
    48 * Progression.G P g k l = crossDB P g N w +
      crossDB P g N (fun i => w (N - i)) - 6 * crossCC P g N w := by
  intro w
  let f := fun i => Progression.G P g i (N - i)
  have ha (i) (hi : i ∈ Finset.Icc 2 (N - 2)) :
      (-24 : ℝ) * (w i * crossSecond f i) =
        w i * jetDB P g (N - i) i + w i * jetDB P g i (N - i) -
          6 * (w i * jetCC P g i (N - i)) := by
    rw [Finset.mem_Icc] at hi
    have h := projected_G_second P hg i (N - i) (by omega) (by omega)
    dsimp only [crossSecond, f]
    rw [show N - (i + 1) = N - i - 1 by omega, show N - (i - 1) = N - i + 1 by omega]
    linear_combination -w i * h
  have hs := Finset.sum_congr rfl ha
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    crossDB_mirror P N g w] at hs
  have hu : ∑ i ∈ Finset.Icc 2 (N - 2), w i * crossSecond f i =
      -(2 * Progression.G P g k l) := by
    rw [show w = crossGreen k l from rfl, cross_green_sum f hk hl he]
    dsimp only [f]
    rw [show N - (N - 1) = 1 by omega, show N - k = l by omega, show N - l = k by omega,
      G_symm P g (N - 1) 1, G_symm P g l k, projected_G_one P hg]
    ring
  rw [hu] at hs
  exact (show 48 * Progression.G P g k l = -24 * -(2 * Progression.G P g k l) by ring).trans hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
