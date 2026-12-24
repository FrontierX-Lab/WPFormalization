import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Flat scalar extension and transport of the quotient of cocycles by coboundaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct
open LinearMap

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] [Module.Flat K L]
variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [Module K A] [Module K B] [Module K C]

/-- The original coboundary in the kernel of the differential after flat scalar extension. -/
def tensorCocycleCoboundary (d : B →ₗ[K] C) (c : A →ₗ[K] LinearMap.ker d) :
    (L ⊗[K] A) →ₗ[L] LinearMap.ker (AlgebraTensorModule.lTensor L L d) :=
  (LinearMap.tensorKerEquiv L L d).toLinearMap.comp (AlgebraTensorModule.lTensor L L c)

/-- The tensor of the cohomology quotient is the quotient of the tensor complex's
kernel by the image of the extended coboundary. -/
def flatTensorCocycleQuotient (d : B →ₗ[K] C) (c : A →ₗ[K] LinearMap.ker d) :
    (L ⊗[K] ((LinearMap.ker d) ⧸ LinearMap.range c)) ≃ₗ[L]
      (LinearMap.ker (AlgebraTensorModule.lTensor L L d)) ⧸
        LinearMap.range (tensorCocycleCoboundary (L := L) d c) := by
  let q := (LinearMap.range c).mkQ
  let qL := AlgebraTensorModule.lTensor L L q
  let cL := AlgebraTensorModule.lTensor L L c
  let e := LinearMap.tensorKerEquiv L L d
  let g := qL.comp e.symm.toLinearMap
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hs : Function.Surjective qL := lTensor_surjective _ hq
  have hg : Function.Surjective g := hs.comp e.symm.surjective
  have h₀ : Function.Exact c q := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have h₁ : Function.Exact cL qL := lTensor_exact L h₀ hq
  have he : Function.Exact (tensorCocycleCoboundary (L := L) d c) g :=
    (LinearEquiv.conj_exact_iff_exact cL qL e).mpr h₁
  exact ((Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm).trans
    (g.quotKerEquivOfSurjective hg)).symm

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.AffineH1

variable {R A B C A' B' C' : Type*} [Ring R]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
variable [Module R A] [Module R B] [Module R C]
variable [Module R A'] [Module R B'] [Module R C']

/-- The degree-one comparison restricted to the kernel of the next differential. -/
def cocycleKernelEquiv (d : B →ₗ[R] C) (d' : B' →ₗ[R] C')
    (e₁ : B ≃ₗ[R] B') (e₂ : C ≃ₗ[R] C')
    (h : ∀ x, d' (e₁ x) = e₂ (d x)) : LinearMap.ker d ≃ₗ[R] LinearMap.ker d' := by
  let f := (e₁.toLinearMap.comp (LinearMap.ker d).subtype).codRestrict (LinearMap.ker d')
    (fun x => LinearMap.mem_ker.mpr (by
      change d' (e₁ x.val) = 0
      rw [h, LinearMap.mem_ker.mp x.property, map_zero]))
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (e₁.injective (congrArg Subtype.val hxy))
  · intro y
    have hz : e₁.symm y.val ∈ LinearMap.ker d := LinearMap.mem_ker.mpr (e₂.injective (by
      rw [← h, e₁.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]))
    exact ⟨⟨e₁.symm y.val,hz⟩, Subtype.ext (e₁.apply_symm_apply y.val)⟩

@[simp]
theorem cocycleKernelEquiv_apply_val (d : B →ₗ[R] C) (d' : B' →ₗ[R] C')
    (e₁ : B ≃ₗ[R] B') (e₂ : C ≃ₗ[R] C') (h : ∀ x, d' (e₁ x) = e₂ (d x))
    (x : LinearMap.ker d) : (cocycleKernelEquiv d d' e₁ e₂ h x).val = e₁ x.val :=
  rfl

/-- A pair of commuting differential squares identifies the cocycle quotients. -/
def cocycleQuotientCongr (d : B →ₗ[R] C) (d' : B' →ₗ[R] C')
    (c : A →ₗ[R] LinearMap.ker d) (c' : A' →ₗ[R] LinearMap.ker d')
    (e₀ : A ≃ₗ[R] A') (e₁ : B ≃ₗ[R] B') (e₂ : C ≃ₗ[R] C')
    (h₀ : ∀ x, e₁ (c x).val = (c' (e₀ x)).val) (h₁ : ∀ x, d' (e₁ x) = e₂ (d x)) :
    ((LinearMap.ker d) ⧸ LinearMap.range c) ≃ₗ[R] ((LinearMap.ker d') ⧸ LinearMap.range c') := by
  let e := cocycleKernelEquiv d d' e₁ e₂ h₁
  refine Submodule.Quotient.equiv _ _ e ?_
  have h : e.toLinearMap.comp c = c'.comp e₀.toLinearMap :=
    LinearMap.ext fun x => Subtype.ext (h₀ x)
  rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ e₀.range]

end WP.AlgebraicGeometry.AffineH1
