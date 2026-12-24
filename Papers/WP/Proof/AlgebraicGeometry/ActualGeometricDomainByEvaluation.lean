import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantAffineFieldSectionTests
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Jacobson.Polynomial
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-! Irreducibility after scalar extension from an algebraically closed field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

variable {K L D : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [CommRing D] [Algebra K D] [IsDomain D] [Algebra.FiniteType K D]

private theorem detect (x : D) (h : ∀ p : D →ₐ[K] K, p x = 0) : x = 0 := by
  let : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ (⊥ : Ideal D).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    let : m.IsMaximal := hm
    let : Field (D ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite K (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    let p : (D ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply p.injective
    rw [map_zero]
    exact h (p.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx
  exact IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩

omit [IsAlgClosed K] [IsDomain D] [Algebra.FiniteType K D] in
/-- If the evaluations of a tensor vanish on a set of points, a nonzero
element of the original domain vanishes on the same set unless the tensor is zero. -/
private theorem witness (z : D ⊗[K] L) (hz : z ≠ 0) :
    ∃ d : D, d ≠ 0 ∧ ∀ f : D →ₐ[K] K, actualFieldTestTensorMap f z = 0 → f d = 0 := by
  by_contra! h
  let I := {f : D →ₐ[K] K // actualFieldTestTensorMap f z = 0}
  apply hz
  apply actualFieldTestTensorMap_zero (fun i : I => i.val) _ z (fun i => i.property)
  intro d hd
  by_contra hn
  obtain ⟨f,hf,hne⟩ := h d hn
  exact hne (hd ⟨f,hf⟩)

/-- Tensoring a finite-type domain over an algebraically closed field
with any extension field produces a domain. -/
theorem tensor_domain (K D L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    [CommRing D] [Algebra K D] [IsDomain D] [Algebra.FiniteType K D] : IsDomain (D ⊗[K] L) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  by_contra! h
  obtain ⟨x,hx,ha⟩ := witness a h.1
  obtain ⟨y,hy,hb⟩ := witness b h.2
  apply mul_ne_zero hx hy
  apply detect (K := K)
  intro f
  rw [map_mul]
  have hf := congrArg (actualFieldTestTensorMap f) hab
  rw [map_mul, map_zero] at hf
  exact mul_eq_zero.mpr ((mul_eq_zero.mp hf).imp (ha f) (hb f))

end WP.AlgebraicGeometry.MarkedCurves.StableReal
