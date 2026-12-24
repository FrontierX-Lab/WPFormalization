import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Projectivity of finite presentations flat over the base and over geometric fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct TensorProduct.AlgebraTensorModule
open scoped TensorProduct

namespace WP.AlgebraicGeometry

section Tensor

variable {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
    [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
    {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

private theorem twice (f : V →ₗ[A] W) :
    Function.Injective ((f.baseChange B).lTensor K) ↔ Function.Injective (f.lTensor K) := by
  let e := (cancelBaseChange A B B K V).symm
  let j := (cancelBaseChange A B B K W).symm
  have h (x : K ⊗[A] V) : (f.baseChange B).lTensor K (e x) = j (f.lTensor K x) := by
    induction x with
    | tmul => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  constructor
  · intro hi a b hab
    apply e.injective
    apply hi
    rw [h, h, hab]
  · intro hi a b hab
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [h, h] at hab
    exact congrArg e (hi (j.injective hab))

end Tensor

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {V W M : Type} [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private theorem overFibre (K : Type) [Field K] [Algebra R K] (i : V →ₗ[A] W)
    (hi : Function.Injective ((i.restrictScalars R).lTensor K)) :
    Function.Injective (i.baseChange (A ⊗[R] K)) := by
  let e := cancelBaseChange R A A V K
  let j := cancelBaseChange R A A W K
  have h (x : V ⊗[A] (A ⊗[R] K)) :
      j (i.rTensor (A ⊗[R] K) x) = (i.restrictScalars R).rTensor K (e x) := by
    induction x with
    | tmul v y =>
      induction y with
      | tmul a b =>
        change (a • i v) ⊗ₜ[R] b = i (a • v) ⊗ₜ[R] b
        rw [map_smul]
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  apply (i.lTensor_inj_iff_rTensor_inj (A ⊗[R] K)).mpr
  intro x y hxy
  apply e.injective
  apply ((i.restrictScalars R).lTensor_inj_iff_rTensor_inj K).mp hi
  rw [← h, ← h, hxy]

private theorem testedPresentation [Module.Flat R M]
    (K : Type) [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    [Module.Flat (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M)]
    (i : V →ₗ[A] W) (d : W →ₗ[A] M) (hi : Function.Injective i)
    (hd : Function.Surjective d) (hex : Function.Exact i d) :
    Function.Injective (i.lTensor K) := by
  let T := A ⊗[R] K
  let φ := Algebra.TensorProduct.lift ((Algebra.ofId A K).restrictScalars R)
    (AlgHom.id R K) (fun a b => Commute.all _ _)
  let : Algebra T K := φ.toRingHom.toAlgebra
  let : IsScalarTower A T K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A K a = φ (a ⊗ₜ[R] (1 : K))
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have h : Function.Injective (i.baseChange T) := overFibre K i
    (LinearMap.lTensor_injective_of_exact_of_flat (d.restrictScalars R) hd
      (i.restrictScalars R) hi hex K)
  have e : Function.Exact (i.baseChange T) (d.baseChange T) :=
    lTensor_exact T hex hd
  apply (twice (B := T) (K := K) i).mp
  exact LinearMap.lTensor_injective_of_exact_of_flat (d.baseChange T)
    (LinearMap.baseChange_surjective T hd) (i.baseChange T) h e K

variable (R) [IsLocalRing A]

/-- A finite presentation at a local point is free when the underlying module
is flat over the ground and its scalar extension to the chosen geometric fibre
is flat over the corresponding fibre algebra. No noetherian assumption is used. -/
theorem actualLocalFree_of_geometricFibre
    (N : Type) [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [Module.FinitePresentation A N] [Module.Flat R N]
    (K : Type) [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    [Algebra (IsLocalRing.ResidueField A) K] [IsScalarTower A (IsLocalRing.ResidueField A) K]
    [Module.Flat (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] N)] :
    Module.Free A N := by
  obtain ⟨n, d, hd⟩ := Module.Finite.exists_fin' A N
  let i := d.ker.subtype
  let : Module.Finite A d.ker := Module.Finite.of_fg (Module.FinitePresentation.fg_ker d hd)
  have h := LinearMap.exact_subtype_ker_map d
  apply Module.free_of_lTensor_residueField_injective i d hd h
  let k := IsLocalRing.ResidueField A
  have hinj : Function.Injective (i.lTensor K) :=
    testedPresentation (R := R) K i d d.ker.injective_subtype hd h
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective k K (i.baseChange k)).mp
  exact (twice (B := k) (K := K) i).mpr hinj

end WP.AlgebraicGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

section Localize

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

private theorem freeAtPrime {V W : Type} [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [Module.Finite A V] [Module.Finite A W] [Module.Free A W]
    (i : V →ₗ[A] W) (d : W →ₗ[A] M) (hd : Function.Surjective d) (hex : Function.Exact i d)
    (B : Type) [CommRing B] [Algebra A B] [IsLocalRing B]
    (K : Type) [Field K] [Algebra B K] [Algebra A K] [IsScalarTower A B K]
    [Algebra (IsLocalRing.ResidueField B) K] [IsScalarTower B (IsLocalRing.ResidueField B) K]
    (h : Function.Injective (i.lTensor K)) : Module.Free B (B ⊗[A] M) := by
  let k := IsLocalRing.ResidueField B
  apply Module.free_of_lTensor_residueField_injective (i.baseChange B) (d.baseChange B)
    (LinearMap.baseChange_surjective B hd) (lTensor_exact B hex hd)
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective k K
    ((i.baseChange B).baseChange k)).mp
  exact (twice (B := k) (K := K) (i.baseChange B)).mpr ((twice (B := B) (K := K) i).mpr h)

end Localize

set_option maxHeartbeats 800000 in
-- The two residue extensions have distinct scalar towers at each maximal ideal.
/-- Projectivity of a finite presentation follows from flatness over the ground and
flatness on all the algebraically closed geometric fibres of that ground. -/
theorem actualProjective_of_flatGeometricFibres {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (M : Type) [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [Module.FinitePresentation A M] [Module.Flat R M]
    (hf : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Module.Flat (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M)) : Module.Projective A M := by
  obtain ⟨n, d, hd⟩ := Module.Finite.exists_fin' A M
  let i := d.ker.subtype
  let : Module.Finite A d.ker := Module.Finite.of_fg (Module.FinitePresentation.fg_ker d hd)
  have h := LinearMap.exact_subtype_ker_map d
  apply Module.projective_of_localization_maximal
  intro P hP
  let B := Localization.AtPrime P
  let k := IsLocalRing.ResidueField B
  let K := AlgebraicClosure k
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Flat (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M) := hf K
  have hi := testedPresentation (R := R) K i d d.ker.injective_subtype hd h
  let : Module.Free B (B ⊗[A] M) := freeAtPrime i d hd h B K hi
  exact Module.Projective.of_equiv (LocalizedModule.equivTensorProduct P.primeCompl M).symm

end WP.AlgebraicGeometry

end
