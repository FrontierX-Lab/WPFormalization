import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelBaseChange

/-! Identifying the actual affine cover rings and their true projections
identifies the two invariant lines coefficient by coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

local notation "Pair" => B ⊗[A] B
local notation "Pair'" => C ⊗[A] C

private abbrev K (u : (B ⊗[A] B)ˣ) := LinearMap.ker (affineCechInvariantDifference u)

private abbrev q (e : B ≃ₐ[A] C) : Pair ≃ₐ[A] Pair' := Algebra.TensorProduct.congr e e

/-- The two projections of the changed affine cover induce the same
invariant equation under an actual ring equivalence. -/
theorem affineCechInvariantDifference_coverEquiv (e : B ≃ₐ[A] C) (u : Pairˣ) (x : B) :
    affineCechInvariantDifference (Units.map (q e).toMonoidHom u) (e x) =
      q e (affineCechInvariantDifference u x) := by
  rw [affineCechInvariantDifference_apply, affineCechInvariantDifference_apply]
  change ((e x) ⊗ₜ[A] (1 : C)) * q e (u : Pair) - (1 : C) ⊗ₜ[A] e x =
    q e ((x ⊗ₜ[A] (1 : B)) * (u : Pair) - (1 : B) ⊗ₜ[A] x)
  simp only [map_sub, map_mul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, map_one]

/-- The literal Čech invariant modules agree under the actual cover
isomorphism. The map sends an invariant coefficient through that same ring map. -/
def affineCechInvariantKernel_coverEquiv (e : B ≃ₐ[A] C) (u : Pairˣ) :
    K u ≃ₗ[A] K (Units.map (q e).toMonoidHom u) := by
  let f : K u →ₗ[A] K (Units.map (q e).toMonoidHom u) :=
    (e.toLinearMap.comp (K u).subtype).codRestrict _ fun x => by
      apply LinearMap.mem_ker.mpr
      change affineCechInvariantDifference (Units.map (q e).toMonoidHom u) (e x) = 0
      rw [affineCechInvariantDifference_coverEquiv, LinearMap.mem_ker.mp x.property, map_zero]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro y
    let x := e.symm (y : C)
    have hx : x ∈ K u := by
      apply LinearMap.mem_ker.mpr
      apply (q e).injective
      rw [map_zero, ← affineCechInvariantDifference_coverEquiv]
      change affineCechInvariantDifference _ (e (e.symm (y : C))) = 0
      rw [AlgEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.mp y.property
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    exact e.apply_symm_apply (y : C)

/-- The recovered invariant section keeps its exact changed coefficient. -/
theorem affineCechInvariantKernel_coverEquiv_apply (e : B ≃ₐ[A] C) (u : Pairˣ) (x : K u) :
    (affineCechInvariantKernel_coverEquiv e u x : C) = e x := rfl

end WP.AlgebraicGeometry
