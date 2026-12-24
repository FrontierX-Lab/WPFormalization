import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre
import Mathlib.Algebra.Polynomial.Roots

/-! Arbitrarily many alternating crossings of a separating cuff.
Multiplication by exp(t) clears the negative power of exp(t) from each
crossing pair. At zero the resulting polynomial matrix has only its
first column, and the top entry remains nonzero under products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspTwist

open Set Polynomial
open scoped MatrixGroups Polynomial
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val diagonal_inv)
open WP.V5.BoundaryRelabelProposal

abbrev Pair := SL(2, ℝ) × SL(2, ℝ)
abbrev Mat (α : Type) := Matrix (Fin 2) (Fin 2) α

def factor (t : ℝ) (p : Pair) : SL(2, ℝ) :=
  p.1 * diagonal t * p.2 * (diagonal t)⁻¹

def cleared (p : Pair) : Mat ℝ[X] :=
  fun i => ![C (p.1 i 0 * p.2 0 0) * Polynomial.X + C (p.1 i 1 * p.2 1 0),
    C (p.1 i 0 * p.2 0 1) * Polynomial.X ^ 2 + C (p.1 i 1 * p.2 1 1) * Polynomial.X]

def atValue (t : ℝ) (P : Mat ℝ[X]) : Mat ℝ := fun i j => eval t (P i j)

lemma at_mul (t : ℝ) (P Q : Mat ℝ[X]) :
    atValue t (P * Q) = atValue t P * atValue t Q := by
  ext i j
  simp [atValue, Matrix.mul_apply, Fin.sum_univ_two]

lemma at_one (t : ℝ) : atValue t 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [atValue, Matrix.one_apply, h]

lemma constant (p : Pair) :
    atValue 0 (cleared p) 0 0 = p.1 0 1 * p.2 1 0 ∧
    ∀ i, atValue 0 (cleared p) i 1 = 0 := by
  simp [atValue, cleared]

set_option maxHeartbeats 1200000 in
-- Expand both columns of the two by two conjugated matrix.
lemma at_exp (t : ℝ) (p : Pair) :
    atValue (Real.exp t) (cleared p) = Real.exp t • (factor t p).val := by
  have h : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [factor, diagonal_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    diagonal_val, diagonal_val]
  ext i j
  fin_cases j <;> simp [atValue, cleared, Matrix.mul_apply, Fin.sum_univ_two, h,
    show -t / 2 = -(t / 2) by ring, Real.exp_neg] <;> field_simp

def matrix (w : List Pair) := (w.map cleared).prod

def holonomy (w : List Pair) (t : ℝ) := (w.map (factor t)).prod

def Crosses (w : List Pair) : Prop := ∀ p ∈ w, p.1 0 1 * p.2 1 0 ≠ 0

lemma at_exp_word (w : List Pair) (t : ℝ) :
    atValue (Real.exp t) (matrix w) = Real.exp t ^ w.length • (holonomy w t).val := by
  unfold matrix holonomy
  induction w with
  | nil => simp [at_one]
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, at_mul, at_exp, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ',
      Matrix.SpecialLinearGroup.coe_mul]

lemma leading (w : List Pair) (h : Crosses w) :
    atValue 0 (matrix w) 0 0 ≠ 0 ∧ atValue 0 (matrix w) 0 1 = 0 := by
  induction w with
  | nil => simp [matrix, at_one]
  | cons p w ih =>
    have hv := h p List.mem_cons_self
    obtain ⟨hne, hz⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change atValue 0 (cleared p * matrix w) 0 0 ≠ 0 ∧ atValue 0 (cleared p * matrix w) 0 1 = 0
    rw [at_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (constant p).1, (constant p).2, hz]
    simpa using mul_ne_zero hv hne

def tracePoly (w : List Pair) := (matrix w) 0 0 + (matrix w) 1 1

lemma trace_constant (w : List Pair) (hw : w ≠ []) (h : Crosses w) :
    eval 0 (tracePoly w) ≠ 0 := by
  obtain ⟨h₀, _⟩ := leading w h
  rw [tracePoly, eval_add]
  change atValue 0 (matrix w) 0 0 + atValue 0 (matrix w) 1 1 ≠ 0
  suffices he : atValue 0 (matrix w) 1 1 = 0 by rwa [he, add_zero]
  cases w with
  | nil => exact (hw rfl).elim
  | cons p w =>
    have hz := (leading w (fun q hq => h q (List.mem_cons_of_mem _ hq))).2
    change atValue 0 (cleared p * matrix w) 1 1 = 0
    rw [at_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (constant p).2, hz]

lemma trace_exp (w : List Pair) (t : ℝ) :
    eval (Real.exp t) (tracePoly w) = Real.exp t ^ w.length *
      Matrix.trace (holonomy w t).val := by
  rw [tracePoly, eval_add, Matrix.trace_fin_two, mul_add]
  change atValue (Real.exp t) (matrix w) 0 0 + atValue (Real.exp t) (matrix w) 1 1 = _
  simp [at_exp_word]

theorem trace_finite (w : List Pair) (hw : w ≠ []) (h : Crosses w) (s : ℝ) :
    Set.Finite {t : ℝ | |Matrix.trace (holonomy w t).val| = s} := by
  let P := tracePoly w ^ 2 - C (s ^ 2) * Polynomial.X ^ (2 * w.length)
  have hp : P ≠ 0 := by
    intro he
    have he' := congrArg (eval (0 : ℝ)) he
    have hw' : w.length ≠ 0 := by simpa using hw
    have hz : 2 * w.length ≠ 0 := mul_ne_zero (by decide) hw'
    exact trace_constant w hw h (by simpa [P, zero_pow hz] using he')
  apply ((finite_setOfPred_isRoot hp).preimage Real.exp_injective.injOn).subset
  intro t ht
  change eval (Real.exp t) P = 0
  change |Matrix.trace (holonomy w t).val| = s at ht
  simp only [P, eval_sub, eval_pow, eval_mul, eval_C, eval_X, trace_exp, ← ht,
    sq_abs, mul_pow, mul_comm 2 w.length, pow_mul]
  ring

theorem length_finite (w : List Pair) (hw : w ≠ []) (h : Crosses w)
    (hA : ∀ t : ℝ, 2 < |Matrix.trace (holonomy w t).val|) (s : ℝ) :
    Set.Finite {t : ℝ | translationLength (holonomy w t) = s} := by
  refine (trace_finite w hw h (2 * Real.cosh (s / 2))).subset ?_
  intro t ht
  change translationLength (holonomy w t) = s at ht
  change |Matrix.trace (holonomy w t).val| = _
  rw [← ht, translationLength_eq_arcosh _ (hA t), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.cosh_arcosh (by linarith [hA t])]
  ring

end WP.V5.GenuineChildCut.CuspTwist
end
