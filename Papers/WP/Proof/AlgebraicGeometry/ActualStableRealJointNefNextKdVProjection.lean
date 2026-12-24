import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVInitial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropProjection

/-! Projection of the bilinear terms through the two independent inverse kernels. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

def jetDouble (g n m : ℕ) (f : ℕ → ℕ → ℝ) :=
  F g (fun a => F g (f a) m) n

theorem jetDouble_swap (g n m : ℕ) (f : ℕ → ℕ → ℝ) :
    jetDouble g n m (fun i j => f j i) = jetDouble g m n f := by
  simp only [jetDouble, F, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem jetF_reduce {h g : ℕ} (hh : h ≤ g) {f : ℕ → ℝ}
    (hf : ∀ k, 3 * h < k → f k = 0) (n : ℕ) :
    F g f n = F h f n := by
  unfold F
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  have hx : ¬j < 3 * h + 1 := by simpa using hj
  rw [hf (n + j) (by omega), mul_zero]

theorem jetDouble_product (p q : ℕ → ℕ → ℝ) (hp : ∀ j k, 3 * j < k → p j k = 0)
    (hq : ∀ j k, 3 * j < k → q j k = 0) {h g : ℕ} (hh : h ≤ g) (n m : ℕ) :
    jetDouble g n m (fun a b => ∑ j ∈ Finset.range (h + 1), p j a * q (h - j) b) =
      ∑ j ∈ Finset.range (h + 1), F j (p j) n * F (h - j) (q (h - j)) m := by
  have he : jetDouble g n m
      (fun a b => ∑ j ∈ Finset.range (h + 1), p j a * q (h - j) b) =
      ∑ j ∈ Finset.range (h + 1), F g (p j) n * F g (q (h - j)) m := by
    simp only [jetDouble, F, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [jetF_reduce (h := j) (by omega) (hp j),
    jetF_reduce (h := h - j) (by omega) (hq (h - j))]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
