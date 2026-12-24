import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy
import Papers.WP.Proof.Geometry.NativeCoherentLift.PairedPolygonSigns

/-! The kernel of the original real projective quotient has the two scalar signs. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

private abbrev linearProjection : SL(2, ℝ) →* PSL2 :=
  QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

theorem linear_one_or_neg_one_of_projective_one (A : SL(2, ℝ))
    (h : (QuotientGroup.mk A : PSL2) = 1) :
    A = 1 ∨ A = -1 := by
  have hKer : A ∈ linearProjection.ker := h
  have hC : A ∈ Subgroup.center SL(2, ℝ) :=
    (QuotientGroup.ker_mk' (Subgroup.center SL(2, ℝ))) ▸ hKer
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hC
  have hSq : r ^ 2 = (1 : ℝ) ^ 2 := by simpa using hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with rfl | rfl
  · left
    apply Subtype.ext
    rw [← hA]
    ext j k
    simp [Matrix.scalar_apply, Matrix.one_apply]
  · right
    apply Subtype.ext
    rw [← hA]
    change Matrix.scalar (Fin 2) (-1 : ℝ) = -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    ext j k
    by_cases h : j = k <;> simp [Matrix.scalar_apply, h]

#print axioms linear_one_or_neg_one_of_projective_one

end WP.V5.Stage1.CoherentLift

/-! The actual Möbius derivative identifies the matrix sign with the
choice of its half-angle factor. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local
open UpperHalfPlane

/-- The literal denominator of the original real matrix action. -/
def realMobiusFactor (A : SL(2, ℝ)) (z : ℍ) : ℂ :=
  denom (Matrix.SpecialLinearGroup.mapGL ℝ A) z

theorem realMobiusFactor_ne_zero (A : SL(2, ℝ)) (z : ℍ) :
    realMobiusFactor A z ≠ 0 := denom_ne_zero _ z

@[simp] theorem realMobiusFactor_one (z : ℍ) : realMobiusFactor 1 z = 1 := by
  simp only [realMobiusFactor, map_one, denom_one]

@[simp] theorem realMobiusFactor_neg (A : SL(2, ℝ)) (z : ℍ) :
    realMobiusFactor (-A) z = -realMobiusFactor A z := by
  change (((-A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      (((-A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
    -(((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ))
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg]
  ring

/-- Multiplication gives the exact factor on the transformed original point. -/
theorem realMobiusFactor_mul (A B : SL(2, ℝ)) (z : ℍ) :
    realMobiusFactor (A * B) z = realMobiusFactor A (B • z) * realMobiusFactor B z := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let h := Matrix.SpecialLinearGroup.mapGL ℝ B
  have hpos : 0 < h.det.val := by simp [h]
  change denom (Matrix.SpecialLinearGroup.mapGL ℝ (A * B)) z = denom g (h • z : ℍ) * denom h z
  rw [map_mul, coe_smul_of_det_pos hpos]
  exact denom_cocycle g h z.im_ne_zero

/-- The complex derivative of the actual real Möbius action is the inverse
square of its literal denominator. -/
theorem original_real_mobius_derivative (A : SL(2, ℝ)) (z : ℍ) :
    deriv (fun w : ℂ => ((A • ofComplex w : ℍ) : ℂ)) z = (realMobiusFactor A z ^ 2)⁻¹ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hg : 0 < g.val.det := by simp [g]
  have hd : g.val.det = 1 := by simp [g]
  change deriv (fun w : ℂ => ((g • ofComplex w : ℍ) : ℂ)) z = (denom g z ^ 2)⁻¹
  rw [deriv_smul hg, hd, Complex.ofReal_one, one_div]

/-- An actual projective relation has positive sign precisely when the
product of its matrix factors, evaluated along the original orbit, is one. -/
theorem projective_relation_positive_iff_factor_one (A : SL(2, ℝ)) (z : ℍ)
    (hA : (QuotientGroup.mk A : PSL2) = 1) : A = 1 ↔ realMobiusFactor A z = 1 := by
  rcases linear_one_or_neg_one_of_projective_one A hA with h | h
  · simp [h]
  · subst A
    rw [realMobiusFactor_neg, realMobiusFactor_one]
    constructor
    · intro h
      have h' := congrArg (fun B => realMobiusFactor B z) h
      simp only [realMobiusFactor_neg, realMobiusFactor_one] at h'
      norm_num at h'
    · norm_num

/-- The product keeps the actual intermediate orbit points, in their
matrix multiplication order. -/
def realMobiusFactorsAlongWord : List (SL(2, ℝ)) → ℍ → ℂ
  | [], _ => 1
  | A :: tail, z => realMobiusFactor A (tail.prod • z) * realMobiusFactorsAlongWord tail z

theorem realMobiusFactorsAlongWord_eq (word : List (SL(2, ℝ))) (z : ℍ) :
    realMobiusFactorsAlongWord word z = realMobiusFactor word.prod z := by
  induction word with
  | nil => simp [realMobiusFactorsAlongWord]
  | cons A tail ih => simp only [realMobiusFactorsAlongWord, ih, List.prod_cons, realMobiusFactor_mul]

theorem projective_word_positive_iff_factor_product_one (word : List (SL(2, ℝ))) (z : ℍ)
    (h : (QuotientGroup.mk word.prod : PSL2) = 1) :
    word.prod = 1 ↔ realMobiusFactorsAlongWord word z = 1 := by
  rw [realMobiusFactorsAlongWord_eq]
  exact projective_relation_positive_iff_factor_one word.prod z h

#print axioms original_real_mobius_derivative
#print axioms projective_word_positive_iff_factor_product_one

end WP.V5.Stage1.CoherentLift

/-! The half-angle factor of the actual real Möbius derivative transports
unit tangent directions and reads the sign of closed projective words. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local

/-- The complex direction of the stated vector. -/
def realMobiusUnitDirection (x : ℂ) : ℂ := x / (‖x‖ : ℂ)

theorem realMobiusUnitDirection_mul (x y : ℂ) :
    realMobiusUnitDirection (x * y) = realMobiusUnitDirection x * realMobiusUnitDirection y := by
  simp only [realMobiusUnitDirection, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

theorem norm_realMobiusUnitDirection {x : ℂ} (h : x ≠ 0) : ‖realMobiusUnitDirection x‖ = 1 := by
  simp only [realMobiusUnitDirection, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  exact div_self (norm_ne_zero_iff.mpr h)

@[simp] theorem realMobiusUnitDirection_one : realMobiusUnitDirection 1 = 1 := by
  simp [realMobiusUnitDirection]

@[simp] theorem realMobiusUnitDirection_neg (x : ℂ) :
    realMobiusUnitDirection (-x) = -realMobiusUnitDirection x := by
  simp only [realMobiusUnitDirection, norm_neg, neg_div]

/-- Actual half-phase of the original complex differential, with the
chosen sign of its literal real matrix representative. -/
def realMobiusHalfPhase (A : SL(2, ℝ)) (z : ℍ) : ℂ :=
  realMobiusUnitDirection (realMobiusFactor A z)⁻¹

theorem norm_realMobiusHalfPhase (A : SL(2, ℝ)) (z : ℍ) : ‖realMobiusHalfPhase A z‖ = 1 :=
  norm_realMobiusUnitDirection (inv_ne_zero (realMobiusFactor_ne_zero A z))

@[simp] theorem realMobiusHalfPhase_one (z : ℍ) : realMobiusHalfPhase 1 z = 1 := by
  simp [realMobiusHalfPhase]

@[simp] theorem realMobiusHalfPhase_neg (A : SL(2, ℝ)) (z : ℍ) :
    realMobiusHalfPhase (-A) z = -realMobiusHalfPhase A z := by
  simp [realMobiusHalfPhase]

theorem realMobiusHalfPhase_mul (A B : SL(2, ℝ)) (z : ℍ) :
    realMobiusHalfPhase (A * B) z = realMobiusHalfPhase A (B • z) * realMobiusHalfPhase B z := by
  simp only [realMobiusHalfPhase, realMobiusFactor_mul, mul_inv_rev, realMobiusUnitDirection_mul]
  exact mul_comm _ _

/-- The derivative transports the original unit tangent by the actual
square of the half-phase, including the direction of its sign. -/
theorem realMobius_unit_tangent_transport (A : SL(2, ℝ)) (z : ℍ) (u : ℂ) :
    realMobiusUnitDirection (deriv (fun w : ℂ => ((A • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z * u) =
      realMobiusHalfPhase A z ^ 2 * realMobiusUnitDirection u := by
  rw [original_real_mobius_derivative, ← inv_pow, realMobiusUnitDirection_mul, pow_two, pow_two,
    realMobiusUnitDirection_mul, realMobiusHalfPhase]

/-- For an actual projective relation, its half-phase is exactly its
central sign, regardless of the original basepoint. -/
theorem projective_relation_positive_iff_halfPhase_one (A : SL(2, ℝ)) (z : ℍ)
    (hA : (QuotientGroup.mk A : PSL2) = 1) : A = 1 ↔ realMobiusHalfPhase A z = 1 := by
  rcases linear_one_or_neg_one_of_projective_one A hA with h | h
  · simp [h]
  · subst A
    rw [realMobiusHalfPhase_neg, realMobiusHalfPhase_one]
    constructor
    · intro h
      have h' := congrArg (fun B => realMobiusHalfPhase B z) h
      simp only [realMobiusHalfPhase_neg, realMobiusHalfPhase_one] at h'
      norm_num at h'
    · norm_num

#print axioms realMobius_unit_tangent_transport
#print axioms projective_relation_positive_iff_halfPhase_one

end WP.V5.Stage1.CoherentLift

/-! A linear product along an actual projective vertex relation has an
exact central sign, read via the corresponding projective word. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local

private abbrev projectLinear : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem vertexOrderedWord_project_real {n : ℕ} (Γ : Subgroup PSL2) (σ : Equiv.Perm (Fin n))
    (a : Fin n → Γ) (A : Fin n → SL(2, ℝ))
    (hA : ∀ j, (QuotientGroup.mk (A j) : PSL2) = (a j).val) (i : Fin n) (k : ℕ) :
    (QuotientGroup.mk (vertexOrderedWord σ A i k) : PSL2) = (vertexOrderedWord σ a i k).val := by
  change projectLinear (vertexOrderedWord σ A i k) = Γ.subtype (vertexOrderedWord σ a i k)
  rw [vertexOrderedWord_map, vertexOrderedWord_map]
  exact congrArg (fun f : Fin n → PSL2 => vertexOrderedWord σ f i k) (funext hA)

theorem vertexOrderedWord_central_sign_real {n : ℕ} (Γ : Subgroup PSL2) (σ : Equiv.Perm (Fin n))
    (a : Fin n → Γ) (A : Fin n → SL(2, ℝ))
    (hA : ∀ j, (QuotientGroup.mk (A j) : PSL2) = (a j).val) (i : Fin n) (k : ℕ)
    (hCycle : vertexOrderedWord σ a i k = 1) :
    vertexOrderedWord σ A i k = 1 ∨ vertexOrderedWord σ A i k = -1 := by
  apply linear_one_or_neg_one_of_projective_one
  rw [vertexOrderedWord_project_real Γ σ a A hA, hCycle, Subgroup.coe_one]

#print axioms vertexOrderedWord_central_sign_real

end WP.V5.Stage1.CoherentLift
