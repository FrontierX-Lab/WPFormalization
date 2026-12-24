import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta

/-! A signed pair of shifted gap integrals merges a labelled boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Polynomial

theorem pick_add (a : ℕ) (f g : ℝ → ℝ) :
    pick a (fun x => f x + g x) = pick a f + pick a g := (pick a).map_add f g

theorem pick_sum {ι : Type} (a : ℕ) (I : Finset ι) (f : ι → ℝ → ℝ) :
    pick a (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, pick a (f i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun x => (Finset.sum_apply x I f).symm)

theorem pick_shift (a n : ℕ) (y : ℝ) :
    pick a (fun x => M n (x + y)) =
      if 2 * a + 1 ≤ n then M (n - (2 * a + 1)) y else 0 := by
  let p : ℝ[X] := (Polynomial.X + Polynomial.C y) ^ n *
    Polynomial.C ((n.factorial : ℝ)⁻¹)
  have H : (fun x => M n (x + y)) = (fun x => p.eval x) := by
    funext x
    simp [M, p, div_eq_mul_inv]
  rw [H, pick_eval]
  simp only [p, coeff_mul_C, coeff_X_add_C_pow]
  split
  next h =>
    have he : (↑(n.choose (2 * a + 1)) : ℝ) * (2 * a + 1).factorial *
        (n - (2 * a + 1)).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    unfold M
    field_simp
    rw [← he]
    ring
  next h => simp [Nat.choose_eq_zero_of_lt (by omega : n < 2 * a + 1)]

theorem pick_pair (a k : ℕ) (y : ℝ) :
    pick a (fun x => pair x y (D k)) =
      if a ≤ k + 1 then ((2 : ℝ) * (k + 1 - a : ℕ) + 1) * D (k + 1 - a) y else 0 := by
  simp only [pair, gap_D, pick_const, pick_add, sub_eq_add_neg]
  change y / 2 * (pick a (fun x => M (2 * (k + 1) + 1) (x + y)) +
    pick a (fun x => M (2 * (k + 1) + 1) (x + -y))) = _
  rw [pick_shift, pick_shift]
  split
  next h =>
    rw [ite_eq_left (by omega : a ≤ k + 1), show 2 * (k + 1) + 1 - (2 * a + 1) =
      2 * (k + 1 - a) by omega]
    unfold M D
    rw [Even.neg_pow (even_two_mul _) y, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
    ring
  next h => simp [show ¬ a ≤ k + 1 by omega]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
