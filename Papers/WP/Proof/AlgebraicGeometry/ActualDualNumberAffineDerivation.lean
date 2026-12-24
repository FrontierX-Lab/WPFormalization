import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic

/-! Read the derivative of an actual dual-number affine endomorphism
that reduces to the identity, including its restriction to actual marks. -/

noncomputable section
set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]

/-- The derivative is the second component on the original affine
functions, given identity reduction on the first component. -/
def actualDualNumberAffineDerivation (f : A[ε] →ₐ[K] A[ε])
    (h : ∀ a : A, (f (inl a)).fst = a) : Derivation K A A where
  toLinearMap := ((sndHom (R := A) (M := A)).restrictScalars K).comp
    (f.toLinearMap.comp (inlAlgHom K A A).toLinearMap)
  map_one_eq_zero' := by
    change (f (inlAlgHom K A A 1)).snd = 0
    simp
  leibniz' a b := by
    change (f (inlAlgHom K A A (a * b))).snd =
      a • (f (inl b)).snd + b • (f (inl a)).snd
    rw [map_mul, map_mul, DualNumber.snd_mul]
    change (f (inl a)).fst * (f (inl b)).snd + (f (inl a)).snd * (f (inl b)).fst = _
    rw [h a, h b, smul_eq_mul, smul_eq_mul, mul_comm b]

/-- When the base dual parameter is fixed, the derivative completely
detects whether the actual affine endomorphism is the identity. -/
theorem actualDualNumberAffine_eq_id_of_derivation_zero (f : A[ε] →ₐ[K] A[ε])
    (h : ∀ a : A, (f (inl a)).fst = a) (he : f (DualNumber.eps : A[ε]) = DualNumber.eps)
    (hZero : actualDualNumberAffineDerivation f h = 0) : f = AlgHom.id K A[ε] := by
  have hInl : f.comp (inlAlgHom K A A) = inlAlgHom K A A := by
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext (h a)
    change actualDualNumberAffineDerivation f h a = 0
    exact DFunLike.congr_fun hZero a
  apply DualNumber.lift.symm.injective
  apply Subtype.ext
  rw [DualNumber.coe_lift_symm_apply, DualNumber.coe_lift_symm_apply]
  exact Prod.ext (hInl.trans (AlgHom.id_comp _).symm) he

/-- The original affine marking is extended by the same dual parameter. -/
def actualDualNumberMark (p : A →ₐ[K] K) : A[ε] →ₐ[K] K[ε] :=
  DualNumber.lift ⟨((inlAlgHom K K K).comp p, DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩

private theorem actualDualNumberMark_snd (p : A →ₐ[K] K) (x : A[ε]) :
    (actualDualNumberMark p x).snd = p x.snd := by
  unfold actualDualNumberMark
  rw [DualNumber.lift_apply_apply]
  change ((inl (p x.fst) : K[ε]) + inl (p x.snd) * DualNumber.eps).snd = p x.snd
  simp

/-- An actual affine dual-number endomorphism preserving the actual
mark has derivative vanishing along that mark. -/
theorem actualDualNumberAffineDerivation_mark_zero (f : A[ε] →ₐ[K] A[ε])
    (h : ∀ a : A, (f (inl a)).fst = a) (p : A →ₐ[K] K)
    (hp : (actualDualNumberMark p).comp f = actualDualNumberMark p) (a : A) :
    p (actualDualNumberAffineDerivation f h a) = 0 := by
  have he := congrArg (fun g : A[ε] →ₐ[K] K[ε] => (g (inl a)).snd) hp
  change (actualDualNumberMark p (f (inl a))).snd = (actualDualNumberMark p (inl a)).snd at he
  rw [actualDualNumberMark_snd, actualDualNumberMark_snd, snd_inl, map_zero] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves
