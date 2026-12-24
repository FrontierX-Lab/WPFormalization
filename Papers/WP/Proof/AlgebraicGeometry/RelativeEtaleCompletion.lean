import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Unramified.LocalRing
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletionFlat

/-! A residue-preserving étale chart identifies the actual maximal-adic stalk completions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

variable {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
  [IsNoetherianRing R] [IsNoetherianRing B]

local notation "Rc" => AdicCompletion (maximalIdeal R) R
local notation "Bc" => AdicCompletion (maximalIdeal B) B

/-- The actual completion map is surjective when the original map is unramified and its residue map is surjective. -/
theorem relativeUnramifiedCompletion_surjective (f : R →+* B) [IsLocalHom f]
    (hfinite : f.EssFiniteType) (hunramified : f.FormallyUnramified) (hres : Function.Surjective (ResidueField.map f)) :
    Function.Surjective (adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)) := by
  let G := adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)
  let : Algebra R B := f.toAlgebra
  let : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom f)
  let : Algebra.EssFiniteType R B := RingHom.essFiniteType_algebraMap.mp hfinite
  let : Algebra.FormallyUnramified R B := RingHom.formallyUnramified_algebraMap.mp hunramified
  have hImage : (maximalIdeal Rc).map G = maximalIdeal Bc := by
    rw [localCompletionMap_maximalIdeal, AdicCompletion.maximalIdeal_eq_map (R := B)]
    exact congrArg (Ideal.map (algebraMap B Bc)) (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := B))
  let : IsHausdorff ((maximalIdeal Rc).map G) Bc := hImage.symm ▸ (inferInstance : IsHausdorff (maximalIdeal Bc) Bc)
  apply surjective_of_mk_map_comp_surjective (I := maximalIdeal Rc)
  rw [hImage]
  intro z
  obtain ⟨r, hr⟩ := (AdicCompletion.residueField_map_bijective B).2 z
  obtain ⟨r, rfl⟩ := hres r
  obtain ⟨r, rfl⟩ := residue_surjective r
  refine ⟨algebraMap R Rc r, ?_⟩
  have hG : G (algebraMap R Rc r) = algebraMap B Bc (f r) :=
    RingHom.congr_fun (adicCompletionMap_of_map_le_comp_algebraMap f _ _ _) r
  change residue Bc (G (algebraMap R Rc r)) = z
  rw [hG]
  simpa only [ResidueField.map_residue] using hr

/-- A flat, unramified, essentially finite-type local map with the same residue field induces an isomorphism of actual completions. -/
theorem relativeEtaleCompletion_bijective (f : R →+* B) [IsLocalHom f]
    (hflat : f.Flat) (hfinite : f.EssFiniteType) (hunramified : f.FormallyUnramified)
    (hres : Function.Surjective (ResidueField.map f)) :
    Function.Bijective (adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)) := by
  let G := adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)
  let : Algebra Rc Bc := G.toAlgebra
  let : Module.Flat Rc Bc := RingHom.flat_algebraMap_iff.mp (relativeLocalCompletionMap_flat f hflat hfinite)
  let : IsLocalHom (algebraMap Rc Bc) := localCompletionMap_isLocalHom f
  let : Module.FaithfullyFlat Rc Bc := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨(faithfulSMul_iff_algebraMap_injective Rc Bc).mp inferInstance,
    relativeUnramifiedCompletion_surjective f hfinite hunramified hres⟩

/-- A residue-preserving étale morphism gives an isomorphism of the actual maximal-adic stalk completions. -/
def relativeEtaleStalkCompletionEquiv {X S : Scheme.{u}} (f : X ⟶ S) (x : X) [Etale f]
    [IsNoetherianRing (S.presheaf.stalk (f x))]
    (hres : Function.Surjective (ResidueField.map (f.stalkMap x).hom)) :
    AdicCompletion (maximalIdeal (S.presheaf.stalk (f x))) (S.presheaf.stalk (f x)) ≃+*
      AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) := by
  let g := (f.stalkMap x).hom
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := g.toAlgebra
  let : Algebra.EssFiniteType (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x)
  let : IsNoetherianRing (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing (S.presheaf.stalk (f x)) _
  exact RingEquiv.ofBijective _ (relativeEtaleCompletion_bijective g (Flat.stalkMap f x)
    (LocallyOfFiniteType.stalkMap f x) (FormallyUnramified.stalkMap f x) hres)

end WP.AlgebraicGeometry
