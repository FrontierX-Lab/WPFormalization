import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneLocalizedAffinePositiveReframe
import Mathlib.RingTheory.Localization.Submodule

/-! The existence of an actual affine positive section cover on the
original stable logarithmic line can be checked on principal base opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private theorem localizationNoetherian (r : R) :
    IsLocallyNoetherian (Spec (CommRingCat.of (Localization.Away r))) := by
  let : IsNoetherianRing R := (isLocallyNoetherian_Spec (R := CommRingCat.of R)).mp inferInstance
  exact (isLocallyNoetherian_Spec (R := CommRingCat.of (Localization.Away r))).mpr inferInstance

private abbrev C {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) :=
  actualStableLogarithmicFiniteFrames E

private abbrev O {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) (i : Fin (C E).size) :=
  ((C E).opens i).val

private abbrev away (r : R) := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

private abbrev localFamily (r : R) := cartesianStableFamily F (away r)

set_option maxHeartbeats 1150000 in
-- Local stable frames are first identified with the actual inherited frames.
/-- An affine positive cover of the actual stable logarithmic line on
each principal base open gives an affine positive cover over the original affine base. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_principalCover
    {ι : Type} (r : ι → R)
    (hBase : ∀ z : Spec (CommRingCat.of R), ∃ i : ι,
      z ∈ (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (r i)))
    (hLocal : ∀ i : ι, let _ := localizationNoetherian (r i)
      actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover (localFamily F (r i))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  intro x
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  obtain ⟨i, hi⟩ := hBase (q x)
  let _ := localizationNoetherian (r i)
  let E := localFamily F (r i)
  let f := pullback.fst q (away (r i))
  let H := IsPullback.of_hasPullback q (away (r i))
  let : IsOpenImmersion f := MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip
    (Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) (r i))
  have hX : x ∈ f.opensRange := by
    rw [actualRankOnePowerSections_localization_opensRange (r i) H]
    let a := (Scheme.ΓSpecIso (CommRingCat.of R)).inv (r i)
    change x ∈ F.prestable.curve.basicOpen (q.appTop a)
    exact (Scheme.preimage_basicOpen q a).le hi
  obtain ⟨y, hy⟩ := hX
  obtain ⟨d, hd, s, hsAffine, hsy⟩ := hLocal i y
  let b := actualStableCanonicalLogarithmicLine_baseChangeIso F (away (r i))
  obtain ⟨s₀, hs₀, hx₀⟩ :=
    actualRankOnePowerSections_localization_affineNonvanishing_of_reframe (r i) H
      (O F) (C F).frame (O E) (C E).frame b (C F).covers (C E).covers s hsAffine y hsy
  exact ⟨d, hd, s₀, hs₀, hy ▸ hx₀⟩

end WP.AlgebraicGeometry.MarkedCurves
