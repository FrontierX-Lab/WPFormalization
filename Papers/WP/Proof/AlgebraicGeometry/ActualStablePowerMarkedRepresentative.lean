import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerParameterReconstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedClosedParameterDiagonal

/-! Representability of the original marked isomorphism sheaf over an affine
base where the two high logarithmic systems have projective presentations. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

private theorem cancelComparison {V : Type*} [Category* V] {A B C D : V}
    (f : A ⟶ B) (g : B ⟶ C) (i : C ≅ D) :
    (f ≫ g ≫ i.hom) ≫ 𝟙 _ ≫ i.inv = (𝟙 _ ≫ f) ≫ g := by
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem mapSquare {S T U : Scheme.{0}}
    (F H : StableMarkedCurveFamily S g n) (f : T ⟶ S) (u : U ⟶ T)
    (j : U ⟶ S) (h : u ≫ f = j)
    (x : cartesianStableFamily F f ⟶ cartesianStableFamily H f) :
    let y : cartesianStableFamily F j ⟶ cartesianStableFamily H j :=
      (actualStableMarkedIsomorphismZariskiSheaf F H).obj.map
        (Over.homMk u h : Over.mk j ⟶ Over.mk f).op x
    asIso y ≪≫ cartesianStableFamilyDirectToIterated H f u j h =
      cartesianStableFamilyDirectToIterated F f u j h ≪≫
        (cartesianStableFamilyFunctor u).mapIso (asIso x) := by
  subst j
  intro y
  have hy : y = (cartesianStableFamilyComposition f u).inv.app F ≫
      (cartesianStableFamilyFunctor u).map x ≫ (cartesianStableFamilyComposition f u).hom.app H :=
    actualStableMarkedIsomorphismZariskiSheaf_map_comp F H f u x
  apply Iso.ext
  change y ≫ 𝟙 _ ≫ (cartesianStableFamilyComposition f u).inv.app H =
    (𝟙 _ ≫ (cartesianStableFamilyComposition f u).inv.app F) ≫
      (cartesianStableFamilyFunctor u).map x
  rw [hy]
  exact cancelComparison _ _ ((cartesianStableFamilyComposition f u).app H)

variable {R : Type} [CommRing R] [Algebra ℂ R]
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- Both the ordered marks and the parameter coordinates are imposed by the
closed equalizers on the original finite-type affine parameter scheme. -/
theorem exists_actualStableMarkedRepresentative_of_presentations {k k' : ℕ}
    (hRange : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F k)
    (hH : ActualStablePowerPresentations H k') :
    ∃ Y : Over (Spec (CommRingCat.of R)),
      Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F H).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom := by
  let X := fun (T : Type) [CommRing T] [Algebra R T] => actualStableMarkedScalarTest F H T
  let a := fun (T : Type) [CommRing T] [Algebra R T] (x : X T) =>
    asIso (show cartesianStableFamily F (Spec.algebraMap R T) ⟶
      cartesianStableFamily H (Spec.algebraMap R T) from x)
  obtain ⟨A, _, _, hA, ρ, hnat, _, i, hi, hr⟩ :=
    exists_actualStablePowerParameterReconstruction F H X a hRange hF hH
  let _ := hA
  refine exists_actualStableMarkedIsomorphism_of_unmarkedCoordinateRecovery
    F H A ρ ?_ i hi hr
  intro B D _ _ _ _ f x
  refine hnat B D f x (actualStableMarkedScalarTestMap F H f x) ?_
  exact mapSquare F H (Spec.algebraMap R B) (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Spec.algebraMap R D) (actualSpecMap_algHom_over f) x

end WP.AlgebraicGeometry.MarkedCurves
