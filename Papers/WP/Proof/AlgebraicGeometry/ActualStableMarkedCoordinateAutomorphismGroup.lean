import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedAutomorphismGroupRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalInfinitesimalRestriction

/-! Group-valued points and infinitesimal uniqueness of the relative marked stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

/-- The induced relative group object represents the original marked automorphism
presheaf as groups, with the original Cartesian restriction maps. -/
def actualStableMarkedAutomorphismRepresentative_yonedaGrpIso
    (Y : Over S) (E : (actualStableMarkedIsomorphismZariskiSheaf F F).obj.RepresentableBy Y) :
    letI := actualStableMarkedAutomorphismRepresentative_group F Y E
    yonedaGrpObj (Over.mk Y.hom) ≅ actualStableMarkedAutomorphismGroupPresheaf F := by
  let j : Over.mk Y.hom ≅ Y := Over.isoMk (Iso.refl _) (Category.id_comp _)
  exact yonedaGrpObjIsoOfRepresentableBy _ (actualStableMarkedAutomorphismGroupPresheaf F)
    ((E.ofIsoObj j).ofIso (actualStableMarkedAutomorphismGroupPresheaf_forget F).symm)

/-- The actual affine coordinates give an affine relative stabilizer whose
group-valued points recover the original marked automorphisms. Its formal
unramifiedness gives uniqueness on each original Cartesian test. -/
theorem exists_actualStableMarkedAutomorphismGroup_of_affineCoordinates
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (U : S.AffineOpenCover.{0})
    (D : ∀ i, ActualStableMarkedDiagonalCoordinates
      (cartesianStableFamily F (U.f i)) (cartesianStableFamily F (U.f i))) :
    ∃ (Y : Over S) (E : (actualStableMarkedIsomorphismFppfSheaf F F).obj.RepresentableBy Y),
      (letI := actualStableMarkedAutomorphismRepresentative_group F Y E
       Nonempty (yonedaGrpObj (Over.mk Y.hom) ≅ actualStableMarkedAutomorphismGroupPresheaf F)) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom ∧ FormallyUnramified Y.hom ∧
      LocallyQuasiFinite Y.hom ∧
      ∀ {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i], IsNilpotent i.ker →
        ∀ b : T ⟶ S, Function.Injective
          (fun a : cartesianStableFamily F b ⟶ cartesianStableFamily F b ↦
            (cartesianStableFamilyFunctor i).map a) := by
  obtain ⟨Y, ⟨E⟩, hAff, hType, hUnram, hQF⟩ :=
    exists_actualStableMarkedIsomorphism_of_affineCoordinates F F p U D
  let : FormallyUnramified Y.hom := hUnram
  refine ⟨Y, E, ⟨actualStableMarkedAutomorphismRepresentative_yonedaGrpIso F Y E⟩,
    hAff, hType, hUnram, hQF, ?_⟩
  intro T₀ T i _ hi b
  exact actualStableMarkedCartesianRestriction_injective_of_formallyUnramified F F Y E i hi b

end WP.AlgebraicGeometry.MarkedCurves
