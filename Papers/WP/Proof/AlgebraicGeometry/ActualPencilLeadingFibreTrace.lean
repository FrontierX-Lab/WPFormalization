import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFreeReducedFibreDiscriminant
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterTangent

/-! The affine polynomial basis and the leading fibre of a table. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

open PencilGrad.Table.Carrier

variable {S : Type} [CommRing S] {c : Table w R}
    (h : Good o c) (v : MvPolynomial Bool R →+* S)

theorem chart_coord (x : Carrier h v) (i : ι) :
    (basis h v).repr x i = coordinates h v x i := by
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Pi.basisFun_repr]

theorem chart_basis (i j : ι) :
    coordinates h v (basis h v i) j = if j = i then 1 else 0 := by
  rw [← chart_coord, Basis.repr_self_apply]
  split_ifs <;> grind

theorem chart_unit : basis h v o = 1 := by
  apply (coordinates h v).injective
  funext i
  rw [chart_basis, coord_one]

theorem chart_product (i j k : ι) :
    (basis h v).repr (basis h v i * basis h v j) k = v (entry c i j k) := by
  rw [chart_coord, coord_mul, mult]
  simp [chart_basis]

def infinity (K : Type) [CommRing K] : MvPolynomial Bool K →+* K :=
  MvPolynomial.eval (fun i : Bool => if i then 0 else 1)

theorem terms_leading (c : Table w K) (i j k : ι) :
    topCoeff (w i + w j) (w k) (terms c i j k) = infinity K (entry c i j k) := by
  rw [terms_expand, Bound.top_sum, entry, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with he
  · subst k
    have hz := z.property
    rw [infinity, map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, MvPolynomial.eval_X]
    simp only [Bool.false_eq_true, ↓reduceIte, one_pow, mul_one]
    rw [topCoeff, ite_eq_left (by omega), coeff_C_mul_X_pow]
    split_ifs with h
    · rw [show w i + w j - (w z.val.1 + z.val.2) = 0 by omega, pow_zero, mul_one]
    rw [zero_pow (by omega), mul_zero]
  simp [topCoeff]

theorem chart_trace (i j : ι) :
    Algebra.traceForm S (Carrier h v) (basis h v i) (basis h v j) =
      ∑ a, ∑ l, v (entry c i j l) * v (entry c l a a) := by
  let b := basis h v
  rw [Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace b,
    Algebra.leftMulMatrix_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr ((b i * b j) * b a) a = _
  rw [← b.sum_repr (b i * b j)]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, b, chart_product]

variable {t : Table w K} (ht : Good o t)

theorem leading_trace (i j : ι) :
    topCoeff (w i + w j) 0
      (Algebra.traceForm K[X] (Carrier ht (affine K)) (basis ht (affine K) i)
        (basis ht (affine K) j)) =
    Algebra.traceForm K (Carrier ht (infinity K)) (basis ht (infinity K) i)
      (basis ht (infinity K) j) := by
  rw [chart_trace, chart_trace, Bound.top_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Bound.top_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← terms_leading, ← terms_leading]
  exact (terms_bound t i j l).top_mul (terms_bound t l a a) (by omega)

theorem weighted_of_infinity [CharZero K] [IsReduced (Carrier ht (infinity K))] :
    Weighted w (basis ht (affine K)) := by
  constructor
  · intro i j k
    rw [chart_product]
    exact terms_bound t i j k
  intro y hy
  let b := basis ht (infinity K)
  let x := b.equivFun.symm y
  have hx (i) : b.repr x i = y i := congrFun (b.equivFun.apply_symm_apply y) i
  have h₀ : Algebra.traceForm K (Carrier ht (infinity K)) x = 0 := by
    apply b.ext
    intro j
    have e := hy j
    simp only [leading_trace] at e
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hx, smul_eq_mul]
    exact e
  have he : x = 0 := (actualFiniteReduced_traceForm_nondegenerate K _).1 x
    (fun a => DFunLike.congr_fun h₀ a)
  intro i
  rw [← hx, he, map_zero]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
