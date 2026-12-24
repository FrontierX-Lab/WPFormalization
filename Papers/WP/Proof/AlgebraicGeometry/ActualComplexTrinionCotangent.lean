import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange
import Papers.WP.Proof.Geometry.ActualMarkedConormalTransitions

/-! The intrinsic cotangent of each actual trinion marking is a
trivial line over the whole complex base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.Geometry WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem groundMarkedCotangent_trivial (j : Fin 3) :
    Nonempty (markedCotangent (complexTrinionStableFamily (𝟙 (Spec (CommRingCat.of ℂ)))) j ≅
      unit (Spec (CommRingCat.of ℂ))) := by
  let B := Spec (CommRingCat.of ℂ)
  let F := complexTrinionStableFamily (𝟙 B)
  let z : B := ComponentStability.groundPoint ℂ
  obtain ⟨U,hU,hz,⟨t⟩⟩ := stableMarkedCotangent_locallyTrivial F j z
  let f := hU.fromSpec
  have hr : Set.range (𝟙 B) = Set.range f := by
    rw [hU.range_fromSpec]
    ext x
    have hx : x = z := Subsingleton.elim _ _
    rw [hx]
    exact iff_of_true ⟨z,rfl⟩ hz
  let e := IsOpenImmersion.isoOfRangeEq (𝟙 B) f hr
  have he : e.hom ≫ f = 𝟙 B := IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 B) f hr
  let M := markedCotangent F j
  let c : (Scheme.Modules.pullback (e.hom ≫ f)).obj M ≅ M :=
    (eqToIso (congrArg (fun g : B ⟶ B => (Scheme.Modules.pullback g).obj M) he)).trans
      ((Scheme.Modules.pullbackId B).app M)
  exact ⟨c.symm ≪≫ ((Scheme.Modules.pullbackComp e.hom f).app M).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso t ≪≫ GlobalConormal.unitPullbackIso e.hom⟩

/-- The actual globally defined cotangent line at a chosen mark on the
standard trinion is the pullback of a rank-one line over the ground point. -/
theorem complexTrinionMarkedCotangent_trivial {S : Scheme.{0}}
    (q : S ⟶ Spec (CommRingCat.of ℂ)) (j : Fin 3) :
    Nonempty (markedCotangent (complexTrinionStableFamily q) j ≅ unit S) := by
  let F := complexTrinionStableFamily (𝟙 (Spec (CommRingCat.of ℂ)))
  let c := complexTrinionStableFamilyFromPoint q
  let t := stableMarkedCotangent_baseChangeMap F q j
  have ht : IsIso t := stableMarkedCotangent_baseChangeMap_isIso F q j
  obtain ⟨e⟩ := groundMarkedCotangent_trivial j
  exact ⟨(stableMarkedCotangent_iso c.hom j).symm ≪≫ (@asIso _ _ _ _ t ht).symm ≪≫
    (Scheme.Modules.pullback q).mapIso e ≪≫ GlobalConormal.unitPullbackIso q⟩

end WP.AlgebraicGeometry.MarkedCurves
