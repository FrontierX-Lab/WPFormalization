import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropAverage

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

theorem recover {f g : ℕ → ℝ} {m : ℕ} {a b : ℝ}
    (h : ∀ i, i ≤ m → a * act (K₂) g i ≤ act (K₂) f i ∧ act (K₂) f i ≤ b * act (K₂) g i) :
    a * g m ≤ f m ∧ f m ≤ b * g m := by
  have ht (p : ℕ → ℝ) : act (K₂)⁻¹ (act (K₂) p) = p := by
    rw [act_mul,Bessel.K_inv_mul,act_one]
  have hu := act_bound (K₂)⁻¹ (Bessel.K_inv_nonneg 2) (fun i hi => (h i hi).2)
  rw [ht,ht] at hu
  refine ⟨?_,hu⟩
  rw [← congrFun (ht g) m,← congrFun (ht f) m,act,act,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)).1 (Bessel.K_inv_nonneg _ _)

def Box (P : PsiTheory) (g k : ℕ) (a b : ℝ) : Prop :=
  ∀ i v, k ≤ i → 2 ≤ v → i + v ≤ 3 * g - 1 →
    a * W P g (i + v - 1) ≤ G P g i v ∧ G P g i v ≤ b * W P g (i + v - 1)

theorem avg_bounds (P : PsiTheory) {g k m : ℕ} {a b : ℝ}
    (he : k + m + 1 = 3 * g - 2) (h : Box P g k a b) :
    a * act (K₂) (row P g) m ≤ avg P g k m ∧
      avg P g k m ≤ b * act (K₂) (row P g) m := by
  have ha (j : ℕ) (hj : j ∈ Finset.range (m + 1)) := h k (j + 2) le_rfl (by omega)
    (by have := Finset.mem_range.mp hj; omega)
  rw [← weighted_W P he,avg,Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  · rw [mul_left_comm,show k + j + 1 = k + (j + 2) - 1 by omega]
    exact mul_le_mul_of_nonneg_left (ha j hj).1 (Bessel.A_nonneg _)
  rw [mul_left_comm b,show k + j + 1 = k + (j + 2) - 1 by omega]
  exact mul_le_mul_of_nonneg_left (ha j hj).2 (Bessel.A_nonneg _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
