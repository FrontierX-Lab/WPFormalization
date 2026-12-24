import Papers.WP.Proof.Geometry.ActualCuspWordContinuity
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Recover cusp coordinates and the crossing test from the squares
of traces. All the expressions used for deformation are functions of
projective holonomy. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set
open scoped MatrixGroups

def unitCuspPeriod (P : SL(2, ℝ)) : Prop :=
  P.val = !![1, 1; 0, 1] ∨ P.val = -!![1, 1; 0, 1]

def realCuspProduct (A B : SL(2, ℝ)) : ℝ :=
  (B 0 0 - B 1 0 * (A 0 0 / A 1 0)) * (B 1 0 * (A 0 0 / A 1 0) + B 1 1)

private theorem trace_pair_values (P A : SL(2, ℝ)) (hP : unitCuspPeriod P) :
    Matrix.trace (A * P).val ^ 2 = (Matrix.trace A.val + A 1 0) ^ 2 ∧
    Matrix.trace (A * P⁻¹).val ^ 2 = (Matrix.trace A.val - A 1 0) ^ 2 := by
  change Matrix.trace (A.val * P.val) ^ 2 = _ ∧
    Matrix.trace (A.val * Matrix.adjugate P.val) ^ 2 = _
  rcases hP with h | h <;> rw [h] <;> constructor <;>
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [Matrix.adjugate_fin_two] <;>
    ring

theorem realCuspProduct_left (A B : SL(2, ℝ)) (hc : A 1 0 ≠ 0) :
    realCuspProduct A B * (A 1 0) ^ 2 = -(A⁻¹ * B) 1 0 * (B * A) 1 0 := by
  change realCuspProduct A B * (A 1 0) ^ 2 =
    -(Matrix.adjugate A.val * B.val) 1 0 * (B.val * A.val) 1 0
  norm_num [realCuspProduct, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

theorem realCuspProduct_right (A B : SL(2, ℝ)) (hc : A 1 0 ≠ 0) :
    (1 - realCuspProduct A B) * (A 1 0) ^ 2 = B 1 0 * (A⁻¹ * B * A) 1 0 := by
  have hd := B.property
  rw [Matrix.det_fin_two] at hd
  change (1 - realCuspProduct A B) * (A 1 0) ^ 2 =
    B 1 0 * (Matrix.adjugate A.val * B.val * A.val) 1 0
  simp only [realCuspProduct, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [Matrix.adjugate_fin_two]
  field_simp
  linear_combination -(A 1 0) ^ 2 * hd

variable {G : Type*} [Group G] (ρ : G →* SL(2, ℝ)) (p : G) (hp : unitCuspPeriod (ρ p))

def deckSpectrum (a : G) : ℝ := Matrix.trace (ρ a).val ^ 2

include hp in
theorem cuspWordSquare_eq_entry (a : G) :
    cuspWordSquare (deckSpectrum ρ) p a = (ρ a 1 0) ^ 2 := by
  obtain ⟨h₀, h₁⟩ := trace_pair_values (ρ p) (ρ a) hp
  simp only [cuspWordSquare, deckSpectrum, map_mul, map_inv, h₀, h₁]
  ring

include hp in
theorem cuspWordShift_eq_trace (a : G) (hc : ρ a 1 0 ≠ 0) :
    cuspWordShift (deckSpectrum ρ) p a = Matrix.trace (ρ a).val / ρ a 1 0 := by
  obtain ⟨h₀, h₁⟩ := trace_pair_values (ρ p) (ρ a) hp
  rw [cuspWordShift, cuspWordSquare_eq_entry ρ p hp]
  simp only [deckSpectrum, map_mul, map_inv, h₀, h₁]
  field_simp
  ring

include hp in
theorem cuspWordShift_avoids_endpoints (hfree : ∀ g, Matrix.trace (ρ g).val ≠ 0)
    (a : G) (h : cuspWordSquare (deckSpectrum ρ) p a ≠ 0) :
    cuspWordShift (deckSpectrum ρ) p a ≠ 0 ∧ cuspWordShift (deckSpectrum ρ) p a ≠ 1 := by
  have hc : ρ a 1 0 ≠ 0 := by
    intro hz
    apply h
    rw [cuspWordSquare_eq_entry ρ p hp, hz]
    norm_num
  rw [cuspWordShift_eq_trace ρ p hp a hc]
  refine ⟨div_ne_zero (hfree a) hc, ?_⟩
  intro he
  have ht := pow_ne_zero 2 (hfree (a * p⁻¹))
  rw [map_mul, map_inv, (trace_pair_values _ _ hp).2, (div_eq_one_iff_eq hc).mp he] at ht
  simp at ht

include hp in
theorem cuspWordCrossing_eq_product (a b : G) (hc : ρ a 1 0 ≠ 0) :
    cuspWordCrossing (deckSpectrum ρ) p a b = realCuspProduct (ρ a) (ρ b) := by
  have h₀ := congrArg (fun x : ℝ => x ^ 2) (realCuspProduct_left (ρ a) (ρ b) hc)
  have h₁ := congrArg (fun x : ℝ => x ^ 2) (realCuspProduct_right (ρ a) (ρ b) hc)
  simp only [mul_pow, neg_sq] at h₀ h₁
  simp only [cuspWordCrossing, cuspWordSquare_eq_entry ρ p hp, map_mul, map_inv, ← h₀, ← h₁]
  field_simp
  ring

include hp in
theorem cuspWordCrossing_squares (a b : G) (h : cuspWordSquare (deckSpectrum ρ) p a ≠ 0) :
    let T := cuspWordCrossing (deckSpectrum ρ) p a b
    let C := cuspWordSquare (deckSpectrum ρ) p
    T ^ 2 * C a ^ 2 = C (a⁻¹ * b) * C (b * a) ∧
      (1 - T) ^ 2 * C a ^ 2 = C b * C (a⁻¹ * b * a) := by
  have hc : ρ a 1 0 ≠ 0 := by
    intro hz
    apply h
    rw [cuspWordSquare_eq_entry ρ p hp, hz]
    norm_num
  have h₀ := congrArg (fun x : ℝ => x ^ 2) (realCuspProduct_left (ρ a) (ρ b) hc)
  have h₁ := congrArg (fun x : ℝ => x ^ 2) (realCuspProduct_right (ρ a) (ρ b) hc)
  simp only [cuspWordCrossing_eq_product ρ p hp a b hc, cuspWordSquare_eq_entry ρ p hp,
    map_mul, map_inv]
  simp only [mul_pow, neg_sq] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- Only the squared traces vary continuously in the hypotheses. Neither
the frame nor the pointwise lifts need any regularity. -/
theorem simple_word_test_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (R : X → G →* SL(2, ℝ)) (P : G) (hP : ∀ x, unitCuspPeriod (R x P))
    (hQ : ∀ g, Continuous fun x => deckSpectrum (R x) g)
    (hfree : ∀ x g, Matrix.trace (R x g).val ≠ 0)
    (hstab : ∀ g x, R x g 1 0 = 0 ↔ ∃ n : ℤ, g = P ^ n)
    (a : G) (x y : X) :
    cuspArcTest (deckSpectrum (R x)) P a ↔ cuspArcTest (deckSpectrum (R y)) P a := by
  refine cuspArcTest_iff_of_connected (fun z => deckSpectrum (R z)) hQ P ?_
    (fun g z => cuspWordShift_avoids_endpoints (R z) P (hP z) (hfree z) g)
    (fun g b z => cuspWordCrossing_squares (R z) P (hP z) g b) a x y
  intro g z
  rw [cuspWordSquare_eq_entry (R z) P (hP z)]
  simpa only [sq_eq_zero_iff] using hstab g z

end WP.Geometry.HyperbolicGaps
