import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffinePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceUnramified
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedDimension

/-! Reading pencil algebra identities on the affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

open PencilLift.Homogenize

def affine (R : Type) [CommRing R] : MvPolynomial Bool R →+* R[X] :=
  (MvPolynomial.aeval (fun i : Bool => if i then (1 : R[X]) else X)).toRingHom

def terms (c : Table w R) (i j k : ι) := affine R (entry c i j k)

theorem terms_expand (c : Table w R) (i j k : ι) :
    terms c i j k = ∑ z : Monomial w (w i + w j),
      if z.val.1 = k then C (c ⟨(i,j), z⟩) * X ^ z.val.2 else 0 := by
  simp only [terms, affine, entry, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum,
    apply_ite, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_zero,
    Bool.false_eq_true, ↓reduceIte, one_pow, mul_one]
  rfl

private theorem detect {p : MvPolynomial Bool R}
    (h : evaluate (X : R[X]) p = 0) : p = 0 := by
  let b := (Polynomial.basisMonomials R).reindex (Equiv.punitProd ℕ).symm
  have hb (i : PUnit) (n : ℕ) : b (i,n) = (1 : R[X]) * X ^ n := by
    rw [show b = _ from rfl, Basis.reindex_apply, coe_basisMonomials, one_mul]
    change Polynomial.monomial n 1 = (X : R[X]) ^ n
    rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  apply separates (fun _ : PUnit => 0) (fun _ => (1 : R[X])) X b hb (fun _ => p) _ PUnit.unit
  simp [h]

private theorem expand (c : Table w R) (i j k : ι) :
    evaluate (X : R[X]) (entry c i j k) * X ^ w k =
      C (terms c i j k) * X ^ (w i + w j) := by
  rw [terms_expand, entry, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · subst k
    rw [evaluate, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul, map_pow]
    simp only [Bool.false_eq_true, ↓reduceIte, first, mul_pow]
    have he : z.val.2 + (w i + w j - (w z.val.1 + z.val.2)) + w z.val.1 = w i + w j := by
      have := z.property
      omega
    rw [← mul_assoc, mul_assoc (_ * C (X : R[X]) ^ _), ← pow_add,
      mul_assoc (_ * C (X : R[X]) ^ _), ← pow_add, he]
    rfl
  simp

private theorem triple (c : Table w R) (i j k l : ι) :
    evaluate (X : R[X]) (∑ a, entry c i j a * entry c a k l) * X ^ w l =
      C (∑ a, terms c i j a * terms c a k l) * X ^ (w i + w j + w k) := by
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, mul_assoc, expand, map_mul, pow_add (X : R[X][X]) (w a),
    pow_add (X : R[X][X]) (w i + w j)]
  calc
    _ = evaluate X (entry c i j a) * X ^ w a * C (terms c a k l) * X ^ w k := by ring
    _ = _ := by rw [expand]; ring

theorem good_of_terms (c : Table w R) (ho : w o = 0)
    (h₁ : ∀ i j, terms c o i j = if i = j then 1 else 0)
    (hs : ∀ i j k, terms c i j k = terms c j i k)
    (ha : ∀ i j k l, (∑ a, terms c i j a * terms c a k l) =
      ∑ a, terms c j k a * terms c i a l) : Good o c := by
  have hc (i j k : ι) : entry c i j k = entry c j i k := by
    apply sub_eq_zero.mp
    apply detect
    apply (mul_cancel_right_mem_nonZeroDivisors (monic_X_pow (w k)).mem_nonZeroDivisors).mp
    rw [map_sub, sub_mul, expand, expand, hs, add_comm (w i), sub_self, zero_mul]
  rintro (⟨i, j⟩ | (⟨i, j, k⟩ | ⟨i, j, k, l⟩))
  · apply detect
    apply (mul_cancel_right_mem_nonZeroDivisors (monic_X_pow (w j)).mem_nonZeroDivisors).mp
    rw [equation, map_sub, sub_mul, expand, ho, zero_add, h₁]
    split_ifs with h
    · simp [h]
    simp
  · rw [equation, hc, sub_self]
  apply detect
  apply (mul_cancel_right_mem_nonZeroDivisors (monic_X_pow (w l)).mem_nonZeroDivisors).mp
  rw [equation, map_sub, sub_mul, triple, ha, zero_mul, sub_eq_zero]
  simp_rw [show ∀ a, entry c i a l = entry c a i l from fun _ => hc _ _ _,
    show ∀ a, terms c i a l = terms c a i l from fun _ => hs _ _ _]
  rw [triple, add_assoc, add_comm (w i)]

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
