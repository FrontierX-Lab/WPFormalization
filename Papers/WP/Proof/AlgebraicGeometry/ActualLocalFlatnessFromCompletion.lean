import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! An isomorphism of actual maximal-adic completions detects flatness
and the maximal-ideal equality of the original local map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing AdicCompletion TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

private theorem moduleFlat_of_faithfullyFlat_tower {R S T : Type}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ w hw
  let v := AlgebraTensorModule.lTensor S S w
  let eP := AlgebraTensorModule.cancelBaseChange R S S T P
  let eQ := AlgebraTensorModule.cancelBaseChange R S S T Q
  have hComm (a : T ⊗[S] (S ⊗[R] P)) :
      w.lTensor T (eP a) = eQ (v.lTensor T a) :=
    DFunLike.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange (R := R) (A := S) (B := S) (M := T) w) a
  have hv : Function.Injective (v.lTensor T) := by
    intro x y hxy
    apply eP.injective
    apply Module.Flat.lTensor_preserves_injective_linearMap w hw
    exact (hComm x).trans ((congrArg eQ hxy).trans (hComm y).symm)
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective S T v).mp hv

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)]

private abbrev R' := AdicCompletion (maximalIdeal R) R
private abbrev S' := AdicCompletion (maximalIdeal S) S

/-- Bijectivity of the original local map on maximal-adic completions makes
the original ring map flat and identifies its extended maximal ideal. -/
theorem actualLocalFlatnessFromCompletion
    (h : Function.Bijective (adicCompletionMap_of_map_le (algebraMap R S) (maximalIdeal R)
      (maximalIdeal S) (map_maximalIdeal_le (algebraMap R S)))) :
    Module.Flat R S ∧ (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
  let C := R' (R := R)
  let D := S' (S := S)
  let f := algebraMap R S
  let F := adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal S) (map_maximalIdeal_le f)
  let cAlg : Algebra R D := ((algebraMap S D).comp f).toAlgebra
  let : Algebra R D := cAlg
  let : SMul R D := cAlg.toSMul
  let : SMul S D := (inferInstance : Algebra S D).toSMul
  let : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq' rfl
  let : Module R D := cAlg.toModule
  let E : C ≃ₐ[R] D :=
    { RingEquiv.ofBijective F h with
      commutes' := fun r ↦
        RingHom.congr_fun (adicCompletionMap_of_map_le_comp_algebraMap f _ _ _) r }
  let : Module.Flat R D := Module.Flat.of_linearEquiv E.symm.toLinearEquiv
  let : Module.FaithfullyFlat S D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨moduleFlat_of_faithfullyFlat_tower (T := D), ?_⟩
  apply Ideal.map_injective_of_faithfullyFlat (B := D)
  have hMax : (maximalIdeal C).map F = maximalIdeal D := map_maximalIdeal_of_surjective F h.2
  calc
    _ = (maximalIdeal C).map F := (localCompletionMap_maximalIdeal f).symm
    _ = maximalIdeal D := hMax
    _ = _ := AdicCompletion.maximalIdeal_eq_map

end WP.AlgebraicGeometry
