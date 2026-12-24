import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselModelSeries
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossModel

/-! Realization of the polynomial convolution model from the positive continued fraction. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def PositivePolynomial (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧
    ∀ p : ℝ, f p = ∑ i ∈ Finset.range (m + 1), c i * p ^ i

theorem PositivePolynomial.raise {f : ℝ → ℝ} {m n : ℕ}
    (h : PositivePolynomial m f) (hm : m ≤ n) : PositivePolynomial n f := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨fun i => if i ≤ m then c i else 0, ?_, fun p => ?_⟩
  · intro i
    dsimp only
    split
    · exact hc _
    exact le_rfl
  rw [he]
  calc
    _ = ∑ i ∈ Finset.range (m + 1), (if i ≤ m then c i else 0) * p ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    _ = _ := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) (by
      intro i _ hi
      rw [ite_eq_right (fun hl => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))), zero_mul])

theorem T_poly (m : ℕ) : PositivePolynomial m (fun p => T p m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ => 1, fun _ => zero_le_one, fun p => ?_⟩
      simp [T_zero]
    | succ n =>
      have hh (i : ℕ) (hi : i < n + 1) :
          PositivePolynomial n (fun p => T p i) :=
        (ih i hi).raise (Nat.le_of_lt_succ hi)
      unfold PositivePolynomial at hh
      choose! c hc he using hh
      let a (j : ℕ) := B / ((n : ℝ) + 1) *
        ∑ i ∈ Finset.range (n + 1), c i j * cf (n - i) (P 1)
      refine ⟨fun j => if j = 0 then 0 else a (j - 1), ?_, fun p => ?_⟩
      · intro j
        dsimp only
        split
        · exact le_rfl
        exact mul_nonneg (div_nonneg B_pos.le (by positivity))
          (Finset.sum_nonneg fun i hi =>
            mul_nonneg (hc i (Finset.mem_range.mp hi) _) (P_nonneg _ _))
      dsimp only at he ⊢
      rw [T_step]
      conv => rhs; rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        pow_zero, mul_one, add_zero, a, Finset.mul_sum, Finset.sum_mul]
      conv => rhs; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i (Finset.mem_range.mp hi), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring

theorem model : CrossModel T :=
  ⟨T_poly, fun p q n _ _ => T_conv p q n⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
