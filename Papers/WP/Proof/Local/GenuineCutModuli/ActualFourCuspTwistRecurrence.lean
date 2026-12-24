import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! Absolute recurrences for transverse twists. -/

noncomputable section
set_option autoImplicit false

/-! The two full twist orbits through one diagonal meet only at it and
its opposite. The proof compares a fixed shift in the first orbit to a
noncentral shift in the transverse orbit. -/


open Set

namespace WP.V5.GenuineChildCut.FourCusp

private theorem large_twist_term (x : ℝ) (R : ℤ → ℝ) (hx : 2 < x)
    (hR : ∀ i, 2 < R i) (hl : ∀ i, x * R i ≤ R (i + 1) + R (i - 1)) (B : ℝ) :
    ∃ i, B < R i := by
  by_contra! h
  have hb : BddAbove (range R) := ⟨B, by rintro _ ⟨i, rfl⟩; exact h i⟩
  let M := sSup (range R)
  have hu (i : ℤ) : R i ≤ M := le_csSup hb (mem_range_self i)
  have hM : 0 < M := (zero_lt_two.trans (hR 0)).trans_le (hu 0)
  have h₀ := zero_lt_two.trans hx
  have hcut : M ≤ 2 * M / x := by
    apply csSup_le (range_nonempty R)
    rintro _ ⟨i, rfl⟩
    rw [le_div_iff₀ h₀, mul_comm]
    linarith only [hl i, hu (i + 1), hu (i - 1)]
  have hp := (le_div_iff₀ h₀).mp hcut
  linarith only [hp, mul_lt_mul_of_pos_left hx hM]

private theorem fixed_shift_envelope (x : ℝ) (R : ℤ → ℝ) (hx : 2 < x)
    (hR : ∀ i, 2 < R i) (hp : ∀ i, R (i + 1) ≤ x * R i + R (i - 1))
    (hm : ∀ i, R (i - 1) ≤ x * R i + R (i + 1)) (n : ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, R (k + n) ≤ C * (R k + R (k + 1)) := by
  let U (k : ℤ) := R k + R (k + 1)
  have hu : ∀ k, U (k + 1) ≤ (x + 1) * U k := by
    intro k
    have h := hp (k + 1)
    rw [add_sub_cancel_right] at h
    unfold U
    linarith only [h, mul_pos (zero_lt_two.trans hx) (zero_lt_two.trans (hR k))]
  have hv : ∀ k, U (k - 1) ≤ (x + 1) * U k := by
    intro k
    unfold U
    rw [sub_add_cancel]
    linarith only [hm k, mul_pos (zero_lt_two.trans hx) (zero_lt_two.trans (hR (k + 1)))]
  suffices ∃ C : ℝ, 1 ≤ C ∧ ∀ k, U (k + n) ≤ C * U k by
    obtain ⟨C, hC, hc⟩ := this
    refine ⟨C, hC, fun k => ?_⟩
    exact (le_add_of_nonneg_right (zero_le_two.trans (hR (k + n + 1)).le)).trans (hc k)
  have hx' : 1 ≤ x + 1 := by linarith
  induction n using Int.induction_on with
  | zero => exact ⟨1, le_rfl, fun k => by simp⟩
  | succ i ih =>
    obtain ⟨C, hC, hc⟩ := ih
    refine ⟨(x + 1) * C, one_le_mul_of_one_le_of_one_le hx' hC, fun k => ?_⟩
    rw [← add_assoc, mul_assoc]
    exact (hu _).trans (mul_le_mul_of_nonneg_left (hc k) (zero_le_one.trans hx'))
  | pred i ih =>
    obtain ⟨C, hC, hc⟩ := ih
    refine ⟨(x + 1) * C, one_le_mul_of_one_le_of_one_le hx' hC, fun k => ?_⟩
    rw [← add_sub_assoc, mul_assoc]
    exact (hv _).trans (mul_le_mul_of_nonneg_left (hc k) (zero_le_one.trans hx'))

private theorem directed_tail_large (S : ℤ → ℝ) (y B : ℝ) (hy : 2 < y)
    (hs : ∀ i, 2 < S i) (hl : ∀ i, y * S i ≤ S (i + 1) + S (i - 1))
    (h₀ : S 0 ≤ B) (h₁ : S 1 ≤ B) (hb : B < y) (m : ℤ) (hm : 2 ≤ m) :
    B < S m := by
  have h₂ : B < S 2 := by
    have he := hl 1
    norm_num at he
    linarith only [h₀, hb, he, mul_lt_mul_of_pos_left (hs 1) (zero_lt_two.trans hy)]
  have hu (n : ℕ) : B < S ((n : ℤ) + 2) ∧ S ((n : ℤ) + 1) < S ((n : ℤ) + 2) := by
    induction n with
    | zero => simpa only [Int.ofNat_zero, zero_add] using And.intro h₂ (h₁.trans_lt h₂)
    | succ n ih =>
      have he := hl ((n : ℤ) + 2)
      rw [show (n : ℤ) + 2 + 1 = n + 3 by omega,
        show (n : ℤ) + 2 - 1 = n + 1 by omega] at he
      have hstep : S ((n : ℤ) + 2) < S ((n : ℤ) + 3) := by
        linarith only [he, ih.2,
          mul_lt_mul_of_pos_right hy (zero_lt_two.trans (hs ((n : ℤ) + 2)))]
      rw [Nat.cast_succ, show (n : ℤ) + 1 + 2 = n + 3 by omega,
        show (n : ℤ) + 1 + 1 = n + 2 by omega]
      exact ⟨ih.1.trans hstep, hstep⟩
  have H := (hu (m - 2).toNat).1
  rwa [show ((m - 2).toNat : ℤ) + 2 = m by omega] at H

private theorem off_pair_large (S : ℤ → ℝ) (y B : ℝ) (hy : 2 < y)
    (hs : ∀ i, 2 < S i) (hl : ∀ i, y * S i ≤ S (i + 1) + S (i - 1))
    (h₀ : S 0 ≤ B) (h₁ : S 1 ≤ B) (hb : B < y) (m : ℤ) (hm : m ≠ 0) (hm' : m ≠ 1) :
    B < S m := by
  by_cases h : 2 ≤ m
  · exact directed_tail_large S y B hy hs hl h₀ h₁ hb m h
  let T (i : ℤ) := S (1 - i)
  have ht (i : ℤ) : y * T i ≤ T (i + 1) + T (i - 1) := by
    unfold T
    rw [show 1 - (i + 1) = 1 - i - 1 by omega,
      show 1 - (i - 1) = 1 - i + 1 by omega, add_comm (S _)]
    exact hl _
  have hu := directed_tail_large T y B hy (fun i => hs _) ht
    (by simpa only [T, sub_zero] using h₁) (by simpa only [T, sub_self] using h₀)
    hb (1 - m) (by omega)
  simpa only [T, sub_sub_cancel] using hu

/-- For two transverse twist generators, the shared adjacent orbit
positions at 0 and 1 exhaust the common labels. Only local
Cayley-Hamilton inequalities and the proved opposite-edge identity enter. -/
theorem twisting_orbit_intersection (x : ℝ) (R Y : ℤ → ℝ) (S : ℤ → ℤ → ℝ)
    (hx : 2 < x) (hR : ∀ i, 2 < R i) (hY : ∀ i, 2 < Y i)
    (hl : ∀ i, x * R i ≤ R (i + 1) + R (i - 1))
    (hp : ∀ i, R (i + 1) ≤ x * R i + R (i - 1))
    (hm : ∀ i, R (i - 1) ≤ x * R i + R (i + 1))
    (he : ∀ k, R k ^ 2 + R (k + 1) ^ 2 ≤ x * Y k)
    (hs : ∀ k m, 2 < S k m)
    (hv : ∀ k m, Y k * S k m ≤ S k (m + 1) + S k (m - 1))
    (h₀ : ∀ k, S k 0 = R k) (h₁ : ∀ k, S k 1 = R (k + 1))
    (n m : ℤ) (heq : ∀ k, R (k + n) = S k m) : m = 0 ∨ m = 1 := by
  obtain ⟨C, hC, hbound⟩ := fixed_shift_envelope x R hx hR hp hm n
  obtain ⟨k, hk⟩ := large_twist_term x R hx hR hl (2 * x * C)
  let U := R k + R (k + 1)
  have hx₀ := zero_lt_two.trans hx
  have hU : 0 < U := add_pos (zero_lt_two.trans (hR k)) (zero_lt_two.trans (hR _))
  have hgt : 2 * x * C < U := hk.trans (lt_add_of_pos_right _ (zero_lt_two.trans (hR _)))
  have hsquare : U ^ 2 ≤ 2 * x * Y k := by
    unfold U
    linarith only [he k, sq_nonneg (R k - R (k + 1))]
  have hhigh : C * U < Y k := by
    apply (mul_lt_mul_iff_right₀ hx₀).mp
    linarith only [hsquare, mul_lt_mul_of_pos_right hgt hU]
  have hlo : U ≤ C * U := le_mul_of_one_le_left hU.le hC
  by_contra! hne
  have hS₀ : S k 0 ≤ C * U := by
    rw [h₀]
    exact (le_add_of_nonneg_right (zero_le_two.trans (hR _).le)).trans hlo
  have hS₁ : S k 1 ≤ C * U := by
    rw [h₁]
    exact (le_add_of_nonneg_left (zero_le_two.trans (hR _).le)).trans hlo
  have hbig := off_pair_large (S k) (Y k) (C * U) (hY k) (hs k) (hv k)
    hS₀ hS₁ hhigh m hne.1 hne.2
  exact hbig.not_ge ((heq k) ▸ hbound k)

end WP.V5.GenuineChildCut.FourCusp

/-! Two-sided trace recurrences in an arbitrary real special linear
frame, retaining the sign of the matrix coefficient until the last step. -/


open Matrix
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut.FourCusp

/-- Three triangle inequalities of a signed second-order trace recurrence. -/
structure TwistRecurrence (x : ℝ) (R : ℤ → ℝ) : Prop where
  lower : ∀ i, x * R i ≤ R (i + 1) + R (i - 1)
  upper : ∀ i, R (i + 1) ≤ x * R i + R (i - 1)
  inverse : ∀ i, R (i - 1) ≤ x * R i + R (i + 1)

theorem abs_recurrence_of_signed (a : ℝ) (f : ℤ → ℝ)
    (hf : ∀ n, f (n + 1) + f (n - 1) = a * f n) :
    TwistRecurrence |a| (fun n => |f n|) := by
  constructor
  · intro n
    rw [← abs_mul, ← hf]
    exact abs_add_le _ _
  · intro n
    rw [← abs_mul]
    calc
      _ = |a * f n - f (n - 1)| := congrArg abs (eq_sub_of_add_eq (hf n))
      _ ≤ _ := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a * f n) (-f (n - 1))
  · intro n
    rw [← abs_mul]
    have he : f (n - 1) + f (n + 1) = a * f n := (add_comm _ _).trans (hf n)
    calc
      _ = |a * f n - f (n + 1)| := congrArg abs (eq_sub_of_add_eq he)
      _ ≤ _ := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a * f n) (-f (n + 1))

theorem sl_add_inv_eq_trace (M : SL(2, ℝ)) :
    M.val + (M⁻¹).val = trace M.val • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  change M.val + M.val.adjugate = _
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, trace_fin_two, smul_eq_mul, add_comm]

theorem sl_trace_recurrence (P M Q : SL(2, ℝ)) (n : ℤ) :
    (P * M ^ (n + 1) * Q).val + (P * M ^ (n - 1) * Q).val =
      trace M.val • (P * M ^ n * Q).val := by
  rw [zpow_add, zpow_sub, zpow_one]
  change P.val * ((M ^ n).val * M.val) * Q.val +
      P.val * ((M ^ n).val * (M⁻¹).val) * Q.val =
    trace M.val • (P.val * (M ^ n).val * Q.val)
  rw [← add_mul, ← mul_add, ← mul_add, sl_add_inv_eq_trace, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]

/-- For positive parabolic frames, this matrix entry is the signed
square root of the translated waist trace plus two. -/
theorem sl_entry_recurrence (P M Q : SL(2, ℝ)) :
    TwistRecurrence |trace M.val| (fun n => |(P * M ^ n * Q).val 1 0|) := by
  apply abs_recurrence_of_signed
  intro n
  have h := congrArg (fun W : Matrix (Fin 2) (Fin 2) ℝ => W 1 0)
    (sl_trace_recurrence P M Q n)
  exact h

end WP.V5.GenuineChildCut.FourCusp

/-! Two signed second-order trace recurrences with constant forcing
and the same unbounded absolute profile have the same nonnegative
coefficient. No coherence assumption is needed on the two lifts. -/


namespace WP.V5.GenuineChildCut.FourCusp

/-- The constant term may be different for different word presentations. -/
def AffineRecurrence (x : ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ n, f (n + 1) + f (n - 1) = x * f n + c

variable {x y : ℝ} {f g : ℤ → ℝ}

theorem AffineRecurrence.add (h : AffineRecurrence x f) (k : AffineRecurrence x g) :
    AffineRecurrence x (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨a + b, fun n => by linarith only [ha n, hb n]⟩

private theorem constant_of_next (u : ℤ → ℝ) (h : ∀ i, u (i + 1) = u i) (n : ℤ) :
    u n = u 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h n).trans ih
  | pred n ih =>
    have e := h (-(n : ℤ) - 1)
    rw [sub_add_cancel] at e
    exact e.symm.trans ih

/-- A matrix-entry product in dimension two has the forced recurrence
with coefficient tr(M)²−2. -/
theorem affine_recurrence_product (x : ℝ) (f g : ℤ → ℝ)
    (hf : ∀ n, f (n + 1) + f (n - 1) = x * f n)
    (hg : ∀ n, g (n + 1) + g (n - 1) = x * g n) :
    AffineRecurrence (x ^ 2 - 2) (fun n => f n * g n) := by
  let d := fun n : ℤ => f (n + 1) * g (n + 1) + f (n - 1) * g (n - 1) -
    (x ^ 2 - 2) * (f n * g n)
  have hd (n : ℤ) : d (n + 1) = d n := by
    have hf' := hf (n + 1)
    have hg' := hg (n + 1)
    rw [add_sub_cancel_right] at hf' hg'
    unfold d
    rw [add_sub_cancel_right, eq_sub_of_add_eq hf', eq_sub_of_add_eq hg',
      eq_sub_of_add_eq' (hf n), eq_sub_of_add_eq' (hg n)]
    ring
  refine ⟨d 0, fun n => ?_⟩
  exact (sub_eq_iff_eq_add'.mp (constant_of_next d hd n))

private theorem affine_invariant (c : ℝ) (h : ∀ n, f (n + 1) + f (n - 1) = x * f n + c) :
    ∃ K : ℝ, ∀ n, f (n + 1) * f (n - 1) = f n ^ 2 - c * f n + K := by
  let d := fun i : ℤ => f (i + 1) * f (i - 1) - (f i ^ 2 - c * f i)
  have hd (i : ℤ) : d (i + 1) = d i := by
    have hi := h (i + 1)
    rw [add_sub_cancel_right] at hi
    unfold d
    rw [add_sub_cancel_right, eq_sub_of_add_eq hi, eq_sub_of_add_eq' (h i)]
    ring
  exact ⟨d 0, fun n => sub_eq_iff_eq_add'.mp (constant_of_next d hd n)⟩

private theorem abs_add_of_nonneg_product {u v : ℝ} (h : 0 ≤ u * v) :
    |u| + |v| = |u + v| := by
  rcases mul_nonneg_iff.mp h with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg h.2, abs_of_nonneg (add_nonneg h.1 h.2)]
  · rw [abs_of_nonpos h.1, abs_of_nonpos h.2, abs_of_nonpos (add_nonpos h.1 h.2), neg_add]

private theorem product_eventually_same_sign {u c K : ℝ}
    (h : |c| + |K| + 1 < |u|) : 0 < u ^ 2 - c * u + K := by
  have he : 1 < |u| := by linarith [abs_nonneg c, abs_nonneg K]
  have hb : c * u ≤ |c| * |u| := (le_abs_self _).trans_eq (abs_mul _ _)
  nlinarith only [hb, mul_lt_mul_of_pos_right h (zero_lt_one.trans he),
    sq_abs u, neg_le_abs K, mul_nonneg (abs_nonneg K) (sub_nonneg.mpr he.le), he]

theorem affine_recurrence_slope_le (hx : 0 ≤ x)
    (hf : AffineRecurrence x f) (hg : AffineRecurrence y g)
    (he : ∀ n, |f n| = |g n|) (hu : ∀ B : ℝ, ∃ n, B < |f n|) :
    y ≤ x := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  obtain ⟨K, hK⟩ := affine_invariant c hc
  by_contra! h
  obtain ⟨n, hn⟩ := hu (max (|c| + |K| + 1) ((|c| + |d|) / (y - x)))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hs : 0 ≤ f (n + 1) * f (n - 1) := by
    rw [hK]
    exact (product_eventually_same_sign hn₁).le
  have hl : y * |f n| ≤ x * |f n| + |c| + |d| := by
    calc
      y * |f n| ≤ |y| * |f n| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |y * g n| := by rw [he, abs_mul]
      _ = |g (n + 1) + g (n - 1) - d| := by rw [hd, add_sub_cancel_right]
      _ ≤ |g (n + 1) + g (n - 1)| + |d| := abs_sub _ _
      _ ≤ |g (n + 1)| + |g (n - 1)| + |d| := add_le_add (abs_add_le _ _) le_rfl
      _ = |x * f n + c| + |d| := by
        rw [← he, ← he, abs_add_of_nonneg_product hs, hc]
      _ ≤ x * |f n| + |c| + |d| := by
        have ht := abs_add_le (x * f n) c
        rw [abs_mul, abs_of_nonneg hx] at ht
        exact add_le_add ht le_rfl
  linarith only [hl, (div_lt_iff₀ (sub_pos.mpr h)).mp hn₂]

theorem affine_recurrence_slope_eq (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : AffineRecurrence x f) (hg : AffineRecurrence y g)
    (he : ∀ n, |f n| = |g n|) (hu : ∀ B : ℝ, ∃ n, B < |f n|) :
    x = y := by
  apply le_antisymm _ (affine_recurrence_slope_le hx hf hg he hu)
  apply affine_recurrence_slope_le hy hg hf (fun n => (he n).symm)
  intro B
  obtain ⟨n, hn⟩ := hu B
  exact ⟨n, hn.trans_eq (he n)⟩

end WP.V5.GenuineChildCut.FourCusp

/-! Primitivity of the step of a two-hit twist orbit can be read directly
on the original hyperbolic traces, even when the two chosen word lifts
are only identified up to sign. -/

open Matrix
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut.FourCusp

def conjugatedTrace (P M Q : SL(2, ℝ)) (j : ℤ) :=
  trace ((P * M ^ j * Q * (M ^ j)⁻¹).val)

private theorem coefficient_recurrence (P M Q : SL(2, ℝ)) (i j : Fin 2) (n : ℤ) :
    (P * M ^ (n + 1) * Q).val i j + (P * M ^ (n - 1) * Q).val i j =
      trace M.val * (P * M ^ n * Q).val i j :=
  congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) (sl_trace_recurrence P M Q n)

private theorem inverse_coefficient_recurrence (M : SL(2, ℝ)) (i j : Fin 2) (n : ℤ) :
    ((M ^ (n + 1))⁻¹).val i j + ((M ^ (n - 1))⁻¹).val i j =
      trace M.val * ((M ^ n)⁻¹).val i j := by
  have h := coefficient_recurrence 1 M 1 i j (-n)
  rw [show -n + 1 = -(n - 1) by omega, show -n - 1 = -(n + 1) by omega] at h
  simpa only [one_mul, mul_one, zpow_neg, add_comm] using h

/-- The physical diagonal profile is a sum of four products of matrix
coefficients satisfying the same second-order relation. -/
theorem conjugatedTrace_affine (P M Q : SL(2, ℝ)) :
    AffineRecurrence (trace M.val ^ 2 - 2) (conjugatedTrace P M Q) := by
  have h (i j : Fin 2) : AffineRecurrence (trace M.val ^ 2 - 2)
      (fun n : ℤ => (P * M ^ n * Q).val i j * ((M ^ n)⁻¹).val j i) :=
    affine_recurrence_product _ _ _ (coefficient_recurrence P M Q i j)
      (inverse_coefficient_recurrence M j i)
  have hs := ((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))
  unfold conjugatedTrace
  simpa only [Matrix.SpecialLinearGroup.coe_mul, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two] using hs

private theorem trace_power_lower (M : SL(2, ℝ)) (n : ℤ) :
    |trace M.val| * |trace (M ^ n).val| ≤
      |trace (M ^ (n + 1)).val| + |trace (M ^ (n - 1)).val| := by
  have h := congrArg Matrix.trace (sl_trace_recurrence 1 M 1 n)
  simp only [one_mul, mul_one, trace_add, trace_smul, smul_eq_mul] at h
  rw [← abs_mul, ← h]
  exact abs_add_le _ _

private theorem grow_positive_trace (f : ℤ → ℝ) (x : ℝ) (hx : 2 < x)
    (hf : ∀ n, x * f n ≤ f (n + 1) + f (n - 1)) (h₀ : f 0 = 2) (h₁ : f 1 = x) :
    ∀ k : ℕ, x ≤ f ((k : ℤ) + 1) ∧ f (k : ℤ) < f ((k : ℤ) + 1) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, h₀, h₁]
    exact ⟨le_rfl, hx⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    have h := hf (k + 1)
    rw [add_sub_cancel_right] at h
    have hp := mul_lt_mul_of_pos_right hx ((zero_lt_two.trans hx).trans_le ih.1)
    have he : f ((k : ℤ) + 1) < f ((k : ℤ) + 1 + 1) := by
      linarith only [h, hp, ih.2]
    exact ⟨ih.1.trans he.le, he⟩

theorem primitive_exponent_of_abs_trace_le (M : SL(2, ℝ)) (h : 2 < |trace M.val|)
    (m : ℤ) (hm₀ : m ≠ 0) (hm : |trace (M ^ m).val| ≤ |trace M.val|) :
    m = 1 ∨ m = -1 := by
  let f := fun n : ℤ => |trace (M ^ n).val|
  have h₀ : f 0 = 2 := by norm_num [f, trace_fin_two]
  have h₁ : f 1 = |trace M.val| := by simp only [f, zpow_one]
  have h₂ : f (-1) = |trace M.val| := by
    change |trace (M ^ (-(1 : ℤ))).val| = _
    rw [zpow_neg, zpow_one]
    change |trace M.val.adjugate| = _
    simp [adjugate_fin_two, trace_fin_two, add_comm]
  have hpos (r : ℤ → ℝ) (hr : ∀ n, |trace M.val| * r n ≤ r (n + 1) + r (n - 1))
      (hr₀ : r 0 = 2) (hr₁ : r 1 = |trace M.val|) (n : ℤ) (hn : 2 ≤ n) :
      |trace M.val| < r n := by
    let k := (n - 2).toNat
    have hp := grow_positive_trace r _ h hr hr₀ hr₁ k
    have hq := grow_positive_trace r _ h hr hr₀ hr₁ (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hq
    exact (hp.1.trans_lt hq.2).trans_eq (congrArg r (show (k : ℤ) + 1 + 1 = n by
      unfold k
      omega))
  have hm' : f m ≤ |trace M.val| := hm
  rcases lt_trichotomy m 0 with hn | hn | hn
  · right
    by_contra he
    have hr (j : ℤ) :
        |trace M.val| * f (-j) ≤ f (-(j + 1)) + f (-(j - 1)) := by
      rw [show -(j + 1) = -j - 1 by omega, show -(j - 1) = -j + 1 by omega, add_comm]
      exact trace_power_lower M (-j)
    have ht := hpos (fun j => f (-j)) hr (by rw [neg_zero, h₀]) h₂ (-m) (by omega)
    rw [neg_neg] at ht
    exact (not_lt_of_ge hm' ht).elim
  · exact (hm₀ hn).elim
  · left
    by_contra he
    exact not_lt_of_ge hm' (hpos f (trace_power_lower M) h₀ h₁ m (by omega))

/-- If the same unbounded family has both a single-crossing presentation
and an m-fold twist presentation, the integer exponent is a unit. -/
theorem primitive_exponent_of_conjugated_traces (P M Q A N C : SL(2, ℝ)) (m : ℤ)
    (hM : 2 < |trace M.val|) (hN : |trace N.val| = |trace M.val|)
    (he : ∀ j, |conjugatedTrace A N C j| = |conjugatedTrace P M Q (m * j)|)
    (hu : ∀ B : ℝ, ∃ j, B < |conjugatedTrace A N C j|) :
    m = 1 ∨ m = -1 := by
  have hb (j : ℤ) :
      |conjugatedTrace A N C j| = |conjugatedTrace P (M ^ m) Q j| := by
    rw [he]
    unfold conjugatedTrace
    rw [zpow_mul]
  have hm : m ≠ 0 := by
    intro hz
    obtain ⟨j, hj⟩ := hu |conjugatedTrace P M Q 0|
    rw [he, hz, zero_mul] at hj
    exact lt_irrefl _ hj
  have h₀ : 0 ≤ trace N.val ^ 2 - 2 := by nlinarith [sq_abs (trace N.val)]
  have h := affine_recurrence_slope_le h₀
    (conjugatedTrace_affine A N C) (conjugatedTrace_affine P (M ^ m) Q) hb hu
  apply primitive_exponent_of_abs_trace_le M hM m hm
  rw [← hN]
  refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_
  rw [sq_abs, sq_abs]
  linarith

end WP.V5.GenuineChildCut.FourCusp
