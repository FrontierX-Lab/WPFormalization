import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange

/-! The reduced fibres of a finite free algebra over an affine line in characteristic zero. -/

noncomputable section
set_option autoImplicit false

open Module Polynomial TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry

section Trace

variable (K A : Type) [Field K] [CommRing A] [Algebra K A]

/-- The trace pairing detects every element of a reduced finite algebra,
including products of residue fields. -/
theorem actualFiniteReduced_traceForm_nondegenerate [CharZero K] [IsReduced A]
    [Module.Finite K A] : (Algebra.traceForm K A).Nondegenerate := by
  let : IsArtinianRing A := isArtinian_of_tower K inferInstance
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x h
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : A)
  change x ^ (n + 1) * y = x ^ n * 1 at hy
  have hpow : x ^ n * (1 - x * y) = 0 := by
    rw [mul_sub, ← mul_assoc, ← pow_succ, hy, sub_self]
  have hmul : x * (x * y) = x := by
    have hh : x * (1 - x * y) = 0 := by
      apply eq_zero_of_pow_eq_zero (n := n + 1)
      rw [mul_pow, pow_succ x, pow_succ' (1 - x * y), mul_mul_mul_comm, hpow, zero_mul]
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hh
  have he : IsIdempotentElem (x * y) := by
    change x * y * (x * y) = x * y
    rw [mul_right_comm, hmul]
  have hz : Algebra.lmul K A (x * y) = 0 :=
    (LinearMap.IsIdempotentElem.trace_eq_zero_iff (he.map (Algebra.lmul K A))).mp (h y)
  have he0 : x * y = 0 := (Algebra.lmul_injective (R := K)) (hz.trans (map_zero _).symm)
  rw [he0, mul_zero] at hmul
  exact hmul.symm

/-- A nondegenerate trace form excludes nilpotents in the actual fibre algebra. -/
theorem actualReduced_of_traceForm_nondegenerate
    (h : (Algebra.traceForm K A).Nondegenerate) : IsReduced A := by
  constructor
  intro x hx
  apply h.1 x
  intro y
  exact (Algebra.isNilpotent_trace_of_isNilpotent (R := K)
    ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

end Trace

section BaseChange

variable {R B ι : Type} [CommRing R] [CommRing B] [Algebra R B]
  [Fintype ι] [DecidableEq ι] (b : Basis ι R B)

/-- Scalar change of the original finite free algebra preserves the discriminant
of its original basis, including specialization at a polynomial coordinate. -/
theorem actualFiniteFree_discr_baseChange (S : Type) [CommRing S] [Algebra R S] :
    algebraMap R S (Algebra.discr R b) = Algebra.discr S (b.baseChange S) := by
  let : Module.Free R B := Module.Free.of_basis b
  let : Module.Finite R B := Module.Finite.of_basis b
  rw [Algebra.discr_def, RingHom.map_det, RingHom.mapMatrix_apply, Algebra.discr_def]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
    ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]

/-- Over a characteristic-zero domain the finite free algebra of a reduced
source has nonzero discriminant, by localization at the generic point. -/
theorem actualFiniteFreeReduced_discr_ne_zero [IsDomain R] [CharZero R] [IsReduced B] :
    Algebra.discr R b ≠ 0 := by
  let K := FractionRing R
  let : IsReduced (K ⊗[R] B) := by
    let : Algebra B (K ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
    exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B R⁰)
      (K ⊗[R] B) inferInstance
  let : Module.Finite K (K ⊗[R] B) := Module.Finite.of_basis (b.baseChange K)
  have h : Algebra.discr K (b.baseChange K) ≠ 0 := by
    rw [Algebra.discr_def, Algebra.traceMatrix_of_basis,
      ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact actualFiniteReduced_traceForm_nondegenerate K _
  intro hz
  exact h (by rw [← actualFiniteFree_discr_baseChange, hz, map_zero])

/-- Every specialization avoiding the original discriminant has reduced fibre. -/
theorem actualFiniteFreeReduced_fibre (K : Type) [Field K] [Algebra R K]
    (h : algebraMap R K (Algebra.discr R b) ≠ 0) : IsReduced (K ⊗[R] B) := by
  rw [actualFiniteFree_discr_baseChange, Algebra.discr_def, Algebra.traceMatrix_of_basis,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero] at h
  exact actualReduced_of_traceForm_nondegenerate K _ h

end BaseChange

/-- Every finite free reduced algebra on the affine line has reduced fibres
at all coordinates outside a finite set. -/
theorem actualFiniteFreeReduced_polynomial_fibres (K B : Type) [Field K] [CharZero K]
    [CommRing B] [Algebra K[X] B] [Module.Free K[X] B] [Module.Finite K[X] B] [IsReduced B] :
    ∃ bad : Set K, bad.Finite ∧ ∀ a ∉ bad,
      letI : Algebra K[X] K := (evalRingHom a).toAlgebra
      IsReduced (K ⊗[K[X]] B) := by
  classical
  let b := Module.Free.chooseBasis K[X] B
  let p := Algebra.discr K[X] b
  have h : p ≠ 0 := actualFiniteFreeReduced_discr_ne_zero b
  refine ⟨{a | p.IsRoot a}, Polynomial.finite_setOfPred_isRoot h, ?_⟩
  intro a ha
  let : Algebra K[X] K := (evalRingHom a).toAlgebra
  exact actualFiniteFreeReduced_fibre b K ha

end WP.AlgebraicGeometry
