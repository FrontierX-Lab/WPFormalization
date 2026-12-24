import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDiscriminantDimension

/-! The actual quotient base change computes the dimension of the table deformations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

open scoped TensorProduct

namespace Reduction

variable [Module.Free R B] [Module.Finite R B]

def tensor {S : Type} [CommRing S] [Algebra R S] {d : R}
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ x, algebraMap R S x = 0 ↔ ∃ y, d * y = x) :
    Reduction R B S (S ⊗[R] B) d where
  proj := Algebra.TensorProduct.includeRight
  base := hs
  ker := hk
  onto := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u + v, map_add _ _ _⟩
    | tmul s x =>
      obtain ⟨c, rfl⟩ := hs s
      refine ⟨c • x, ?_⟩
      rw [Algebra.TensorProduct.includeRight_apply, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
  fibre := by
    classical
    intro x
    rw [Algebra.TensorProduct.includeRight_apply]
    constructor
    · intro hx
      let b := Module.Free.chooseBasis R B
      have h (i : Module.Free.ChooseBasisIndex R B) :
          ∃ y, d * y = b.equivFun x i := by
        apply (hk _).mp
        have he := DFunLike.congr_fun (congrArg (b.baseChange S).repr hx) i
        rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, map_zero] at he
        exact he
      choose y hy using h
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext hy
    rintro ⟨y, rfl⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, (hk d).mpr ⟨1, mul_one _⟩, zero_mul,
      TensorProduct.zero_tmul]
  trace := by
    intro x
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.trace_apply,
      ← Algebra.baseChange_lmul, LinearMap.trace_baseChange, Algebra.trace_apply]

def quotient (B : Type) [CommRing B] [Algebra R B] [Module.Free R B] [Module.Finite R B]
    (d : R) : Reduction R B (R ⧸ Ideal.span {d}) ((R ⧸ Ideal.span {d}) ⊗[R] B) d :=
  tensor Ideal.Quotient.mk_surjective (fun x => by
    change Ideal.Quotient.mk _ x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm)

end Reduction

variable {K S A : Type} [Field K] [CommRing S] [CommRing A]
    [Algebra K R] [Algebra K B] [IsScalarTower K R B]
    [Algebra K S] [Algebra K A] [Algebra R S] [Algebra R A] [Algebra S A]
    [IsScalarTower K R S] [IsScalarTower K R A] [IsScalarTower K S A] [IsScalarTower R S A]
    [Module.Free R B] [Module.Free S A] [Module.Finite S A] [Module.Finite K S]
    [Nontrivial S] {d : R}

theorem infinitesimal_dimension (Q : Reduction R B S A d) (h : Denominator R B d)
    {p : S[X]} (hp : p.Monic) (e : AdjoinRoot p ≃ₐ[S] A) :
    finrank K (Deformations R B) = finrank K (TraceDefect R B) := by
  have : Module.Finite K A := Module.Finite.trans S A
  exact ((Q.infinitesimal h).restrictScalars K).finrank_eq.trans
    ((reduced_dimension hp e).trans ((Q.traceDefect h).restrictScalars K).finrank_eq.symm)

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
