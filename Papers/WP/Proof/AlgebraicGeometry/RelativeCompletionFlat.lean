import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.RingHom.Flat
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.RelativeNoetherianLocalCompletion

/-! Flatness of the original essentially finite-type local algebra persists on actual completions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
  [IsNoetherianRing R] [IsNoetherianRing B]

/-- Completion preserves flatness of the actual local map when its target is essentially of finite type. -/
theorem relativeLocalCompletionMap_flat (f : R →+* B) [IsLocalHom f] (hflat : f.Flat) (hfinite : f.EssFiniteType) :
    (adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)).Flat := by
  let Rc := AdicCompletion (maximalIdeal R) R
  let Bc := AdicCompletion (maximalIdeal B) B
  let G := adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)
  let : Algebra R B := f.toAlgebra
  let : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom f)
  let : Module.Flat R B := RingHom.flat_algebraMap_iff.mp hflat
  let : Algebra.EssFiniteType R B := RingHom.essFiniteType_algebraMap.mp hfinite
  let : IsNoetherianRing Rc := noetherianLocalCompletion_of_noetherian R
  let C := Rc ⊗[R] B
  let I : Ideal C := (maximalIdeal B).map (Algebra.TensorProduct.includeRight (R := R) (A := Rc)).toRingHom
  let Cc := AdicCompletion I C
  let : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing Rc C
  let : Module.Flat Rc Cc := Module.Flat.trans Rc C Cc
  let : Algebra Rc Bc := G.toAlgebra
  let E : Bc ≃ₐ[Rc] Cc := {
    __ := RingEquiv.ofBijective (relativeCompletionBaseChangeMap (R := R) (B := B))
      (relativeCompletionBaseChangeMap_bijective (R := R) (B := B))
    commutes' := relativeCompletionBaseChangeMap_commutes (R := R) (B := B)
  }
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv E.toLinearEquiv)

end WP.AlgebraicGeometry
