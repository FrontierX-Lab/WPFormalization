import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortFieldMapIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointShortProjectiveResidueMap
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalResidueSchemeFibreIso

/-! An original short projective morphism over a Noetherian local base is
determined by the affine comparison on the actual closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [IsLocalRing R]

private abbrev k := IsLocalRing.ResidueField R
private abbrev residueBase := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
private abbrev residueCoefficient (c : R) := algebraMap R (k (R := R)) c

variable [CharZero (k (R := R))]

set_option maxHeartbeats 1500000 in
-- The isomorphism on the original residue fibre is transported through the same projections.
/-- Over the original local base, a morphism to the actual short cubic is an
isomorphism if it identifies the marked affine complement on the literal residue fibre. -/
theorem actualOnePointShortProjectiveMap_isIso_of_local_residueMarkedComplement
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (A B : R)
    (f : F.prestable.curve ⟶ projectiveCurve R A B)
    (hBase : f ≫ toBase R A B = F.prestable.projection)
    (V : (cartesianStableFamily F (residueBase (R := R))).prestable.curve.Opens)
    (hV : (V : Set (cartesianStableFamily F (residueBase (R := R))).prestable.curve) =
      (Set.range ((cartesianStableFamily F (residueBase (R := R))).prestable.marks 0))ᶜ)
    (hNonempty :
      (V : Set (cartesianStableFamily F (residueBase (R := R))).prestable.curve).Nonempty)
    (e : V.toScheme ≅
      (chartOpen (k (R := R)) (residueCoefficient A) (residueCoefficient B) 2).toScheme)
    (hRestrict : V.ι ≫ actualOnePointShortProjectiveResidueMap F A B f hBase =
      e.hom ≫ (chartOpen (k (R := R)) (residueCoefficient A) (residueCoefficient B) 2).ι) :
    IsIso f := by
  let G := cartesianStableFamily F (residueBase (R := R))
  let f₀ := actualOnePointShortProjectiveResidueMap F A B f hBase
  let : IsIso f₀ := actualStableOnePoint_shortProjectiveMap_isIso_of_markedComplementIso G
    (residueCoefficient A) (residueCoefficient B) f₀
    (actualOnePointShortProjectiveResidueMap_toBase F A B f hBase) V hV hNonempty e hRestrict
  let E := projectiveCurveBaseChange R (k (R := R)) A B
  let C := pullback.congrHom hBase.symm (rfl : residueBase (R := R) = residueBase (R := R))
  have hMap : actualBaseChangedRelativeMap f (toBase R A B) (residueBase (R := R)) =
      C.inv ≫ f₀ ≫ E.hom := by
    simp only [f₀, actualOnePointShortProjectiveResidueMap, C, E, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hIso : IsIso (actualBaseChangedRelativeMap f (toBase R A B) (residueBase (R := R))) := by
    rw [hMap]
    infer_instance
  let : IsProper (f ≫ toBase R A B) := hBase.symm ▸ F.prestable.proper
  let : IsProper (toBase R A B) := toBase_isProper R A B
  let : Flat (f ≫ toBase R A B) := hBase.symm ▸ F.prestable.flat
  let : LocallyOfFinitePresentation (f ≫ toBase R A B) := hBase.symm ▸ F.prestable.lfp
  exact actualProperRelativeMap_isIso_of_localClosedFibre f (toBase R A B)
    (actualRelativeFibreMap_isIso_at_closedPoint_of_residueBaseChange R f (toBase R A B) hIso)

end WP.AlgebraicGeometry.MarkedCurves
