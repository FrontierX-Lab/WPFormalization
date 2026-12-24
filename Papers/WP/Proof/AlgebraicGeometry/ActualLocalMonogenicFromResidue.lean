import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.AdjoinRoot

/-! A power basis on the actual residue algebra of a finite flat local
algebra lifts to a monic presentation of the original algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- The polynomial of an original power basis gives the literal monic
algebra presentation with its own generator. -/
theorem actualPowerBasisAdjoinRootEquiv [Nontrivial R] (b : PowerBasis R B) :
    ∃ e : AdjoinRoot b.minpolyGen ≃ₐ[R] B, e (AdjoinRoot.root b.minpolyGen) = b.gen := by
  let d := AdjoinRoot.powerBasis' b.minpolyGen_monic
  let h : b.minpolyGen.eval₂ (Algebra.ofId R B) b.gen = 0 := b.aeval_minpolyGen
  let f := AdjoinRoot.liftAlgHom b.minpolyGen (Algebra.ofId R B) b.gen h
  let c : Fin d.dim ≃ Fin b.dim := finCongr b.natDegree_minpolyGen
  let e := d.basis.equiv b.basis c
  have hf : f (AdjoinRoot.root b.minpolyGen) = b.gen := AdjoinRoot.liftAlgHom_root _ _ _ _
  have he : f.toLinearMap = e.toLinearMap := by
    apply d.basis.ext
    intro i
    change f (d.basis i) = e (d.basis i)
    rw [Module.Basis.equiv_apply, PowerBasis.coe_basis, PowerBasis.coe_basis]
    change f (AdjoinRoot.root b.minpolyGen ^ i.val) = b.gen ^ i.val
    rw [map_pow, hf]
  have he' : ⇑f = ⇑e := by
    funext x
    exact DFunLike.congr_fun he x
  let iso := AlgEquiv.ofBijective f (show Function.Bijective f from he'.symm ▸ e.bijective)
  exact ⟨iso, hf⟩

variable [IsLocalRing R] [Module.FinitePresentation R B] [Module.Flat R B]

private abbrev k := IsLocalRing.ResidueField R

set_option maxHeartbeats 800000 in
-- The powers used for Nakayama are the exact powers of one lifted residue generator.
/-- A chosen power basis of the actual residue algebra lifts to a power
basis of the original finite flat algebra with the same powers. -/
theorem actualLocalPowerBasis_liftResidue (b : PowerBasis (k (R := R)) (k (R := R) ⊗[R] B)) :
    ∃ (c : PowerBasis R B), c.dim = b.dim ∧
      ((1 : k (R := R)) ⊗ₜ[R] c.gen) = b.gen := by
  let k := k (R := R)
  have hsurj : Function.Surjective (TensorProduct.mk R k B 1) :=
    TensorProduct.mk_surjective R B k Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := hsurj b.gen
  let v (i : Fin b.dim) := x ^ i.val
  change ((1 : k) ⊗ₜ[R] x) = b.gen at hx
  have hV : (TensorProduct.mk R k B 1) ∘ v = b.basis := by
    funext i
    simp only [Function.comp_apply, v, TensorProduct.mk_apply]
    rw [PowerBasis.coe_basis, ← hx]
    change ((1 : k) ⊗ₜ[R] (x ^ i.val)) = ((1 : k) ⊗ₜ[R] x) ^ i.val
    simp
  obtain ⟨Q, hQ⟩ := Module.exists_basis_of_basis_baseChange v
    (by rw [hV]; exact b.basis.linearIndependent) (by rw [hV]; exact b.basis.span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap
      (IsLocalRing.maximalIdeal R).subtype Subtype.val_injective)
  exact ⟨{gen := x, dim := b.dim, basis := Q, basis_eq_pow := hQ}, rfl, hx⟩

/-- Monogenicity of the actual residue algebra gives a monic presentation
of the original finite flat algebra. -/
theorem actualLocalMonogenicPresentation_of_residuePowerBasis
    (b : PowerBasis (k (R := R)) (k (R := R) ⊗[R] B)) :
    ∃ (p : R[X]) (_ : p.Monic) (e : AdjoinRoot p ≃ₐ[R] B),
      p.natDegree = b.dim ∧
        ((1 : k (R := R)) ⊗ₜ[R] e (AdjoinRoot.root p)) = b.gen := by
  obtain ⟨c, hc, h⟩ := actualLocalPowerBasis_liftResidue b
  obtain ⟨e, he⟩ := actualPowerBasisAdjoinRootEquiv c
  exact ⟨c.minpolyGen, c.minpolyGen_monic, e, c.natDegree_minpolyGen.trans hc, by rw [he,h]⟩

end WP.AlgebraicGeometry
