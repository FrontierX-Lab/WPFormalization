import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A closed immersion between étale local algebras is an isomorphism at the original point. -/

noncomputable section
set_option autoImplicit false

open Algebra IsLocalRing

namespace WP.AlgebraicGeometry

/-- A surjection between actual local algebras étale over the same base is bijective. -/
theorem relativeNodeEtaleLocalSurjection_bijective_of_finiteKernel {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [Nontrivial B] [FormallyEtale R A] [FormallyEtale R B]
    (f : A →ₐ[R] B) (hf : Function.Surjective f)
    (hFG : (RingHom.ker f.toRingHom).FG) :
    Function.Bijective f := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : FormallyEtale A B := FormallyEtale.of_restrictScalars (R := R)
  let I := RingHom.ker (algebraMap A B)
  have hId : I * I = I := (FormallyEtale.iff_of_surjective hf).mp inferInstance
  have hJac : I ≤ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap A B))
  have hZero : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    hFG (by rw [Ideal.smul_eq_mul, hId]) hJac
  exact ⟨(RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr hZero, hf⟩

/-- A surjective comparison over a Noetherian local algebra is bijective. -/
theorem relativeNodeEtaleLocalSurjection_bijective {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsNoetherianRing A] [Nontrivial B] [FormallyEtale R A] [FormallyEtale R B]
    (f : A →ₐ[R] B) (hf : Function.Surjective f) :
    Function.Bijective f :=
  relativeNodeEtaleLocalSurjection_bijective_of_finiteKernel f hf (IsNoetherian.noetherian _)

/-- A surjective local étale comparison from the actual ambient quotient certifies the exact
principal fibre equation. -/
theorem relativeNodeFibreEtaleImmersion_kernel_of_finiteKernel
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [IsLocalRing A] [Nontrivial B] [Algebra R B] [FormallyEtale R B]
    (g : A) [Algebra R (A ⧸ Ideal.span {g})] [FormallyEtale R (A ⧸ Ideal.span {g})]
    (f : (A ⧸ Ideal.span {g}) →ₐ[R] B) (hf : Function.Surjective f)
    (hFG : (RingHom.ker f.toRingHom).FG) :
    RingHom.ker (f.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {g}))) = Ideal.span {g} := by
  let J : Ideal A := Ideal.span {g}
  let : Nontrivial (A ⧸ J) := f.toRingHom.domain_nontrivial
  let : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  have hi := (relativeNodeEtaleLocalSurjection_bijective_of_finiteKernel f hf hFG).1
  ext x
  change f (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
  rw [← map_zero f, hi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The actual fibre equation over a Noetherian ambient. -/
theorem relativeNodeFibreEtaleImmersion_kernel
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [Nontrivial B] [Algebra R B] [FormallyEtale R B]
    (g : A) [Algebra R (A ⧸ Ideal.span {g})] [FormallyEtale R (A ⧸ Ideal.span {g})]
    (f : (A ⧸ Ideal.span {g}) →ₐ[R] B) (hf : Function.Surjective f) :
    RingHom.ker (f.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {g}))) = Ideal.span {g} :=
  relativeNodeFibreEtaleImmersion_kernel_of_finiteKernel g f hf (IsNoetherian.noetherian _)

end WP.AlgebraicGeometry
