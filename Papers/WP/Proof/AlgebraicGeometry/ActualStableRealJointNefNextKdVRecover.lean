import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselInverse

/-! Recover the zeroth entry of any finite row from projected comparisons. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem jetF_act {f : ℕ → ℝ} {g n : ℕ} (hn : n ≤ 3 * g)
    (hf : ∀ i, n < i → f i = 0) {j : ℕ} (hj : j ≤ n) :
    act (Bessel.K 0) (fun i => f (n - i)) j = F g f (n - j) := by
  rw [F_cut (l := j) (by omega) _ (fun i hi => hf _ (by omega)), act]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [Bessel.K_base, show n - (j - i) = n - j + i by omega]

theorem jetF_order {f t : ℕ → ℝ} {g n : ℕ} (hn : n ≤ 3 * g)
    (hf : ∀ i, n < i → f i = 0) (ht : ∀ i, n < i → t i = 0)
    (h : ∀ i, i ≤ n → F g f i ≤ F g t i) : f 0 ≤ t 0 := by
  have hu := act_bound ((Bessel.K 0)⁻¹) (Bessel.K_inv_nonneg 0)
    (f := act (Bessel.K 0) (fun i => f (n - i)))
    (g := act (Bessel.K 0) (fun i => t (n - i))) (m := n) (b := 1)
    (fun i hi => by
      rw [jetF_act hn hf hi, jetF_act hn ht hi, one_mul]
      exact h _ (by omega))
  rw [act_mul, act_mul, Bessel.K_inv_mul, act_one, act_one, one_mul,
    Nat.sub_self] at hu
  exact hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
