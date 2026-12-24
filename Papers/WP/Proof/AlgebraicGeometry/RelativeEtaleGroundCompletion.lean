import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeGroundStalkScalars

/-! The étale completion comparison respects the scalar structure from the original ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}

/-- The original ground acts on the actual completed stalk through the corresponding original stalk. -/
def groundCompletedStalkScalar (q : X ⟶ Spec (CommRingCat.of K)) (x : X) :
    K →+* AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) :=
  (algebraMap (X.presheaf.stalk x) _).comp (groundStalkScalar q x)

/-- The residue-preserving étale completion map preserves the actual ground scalars. -/
theorem relativeEtaleStalkCompletionEquiv_ground (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of K))
    (x : X) [Etale f] [IsNoetherianRing (Y.presheaf.stalk (f x))]
    (hres : Function.Surjective (ResidueField.map (f.stalkMap x).hom)) (c : K) :
    relativeEtaleStalkCompletionEquiv f x hres (groundCompletedStalkScalar q (f x) c) =
      groundCompletedStalkScalar (f ≫ q) x c := by
  let g := (f.stalkMap x).hom
  change adicCompletionMap_of_map_le g (maximalIdeal (Y.presheaf.stalk (f x)))
      (maximalIdeal (X.presheaf.stalk x)) (map_maximalIdeal_le g) (groundCompletedStalkScalar q (f x) c) =
    groundCompletedStalkScalar (f ≫ q) x c
  rw [groundCompletedStalkScalar, groundCompletedStalkScalar, ← RingHom.comp_apply, ← RingHom.comp_assoc,
    adicCompletionMap_of_map_le_comp_algebraMap, RingHom.comp_assoc, groundStalkScalar_natural]

/-- The residue-preserving étale completion isomorphism, with its original ground-algebra structure. -/
def relativeEtaleGroundStalkCompletionEquiv (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of K))
    (x : X) [Etale f] [IsNoetherianRing (Y.presheaf.stalk (f x))]
    (hres : Function.Surjective (ResidueField.map (f.stalkMap x).hom)) :
    letI := (groundCompletedStalkScalar q (f x)).toAlgebra
    letI := (groundCompletedStalkScalar (f ≫ q) x).toAlgebra
    AdicCompletion (maximalIdeal (Y.presheaf.stalk (f x))) (Y.presheaf.stalk (f x)) ≃ₐ[K]
      AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) := by
  letI := (groundCompletedStalkScalar q (f x)).toAlgebra
  letI := (groundCompletedStalkScalar (f ≫ q) x).toAlgebra
  exact AlgEquiv.ofRingEquiv (f := relativeEtaleStalkCompletionEquiv f x hres)
    (relativeEtaleStalkCompletionEquiv_ground f q x hres)

end WP.AlgebraicGeometry
