import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport

/-! Actual positive affine charts persist in the native frames after any
affine base change of the original stable logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K]
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev frames {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) :=
  actualStableLogarithmicFiniteFrames E

private abbrev opens {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) (i : Fin (frames E).size) :=
  ((frames E).opens i).val

private abbrev coeff {X : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (L : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O L i j

set_option maxRecDepth 7000 in
set_option maxHeartbeats 650000 in
-- Transport the literal inverse-image sections into the independently chosen native frames.
/-- The actual stable logarithmic affine positive cover pulls back
under any affine base map, with the same nonvanishing opens. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_pullback
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover (cartesianStableFamily F b) := by
  let E := cartesianStableFamily F b
  let f := pullback.fst F.prestable.projection b
  let U := fun i => f ⁻¹ᵁ opens F i
  let e := actualStableCanonicalLogarithmicLine_baseChangeIso F b
  let L := actualRankOneFrame_pullback (opens F) (frames F).frame f e (frames F).covers
  let w := actualZariskiGluedLine_restrictTransition (opens F) (coeff (opens F) (frames F).frame) f
  have hu : iSup U = ⊤ := f.iSup_preimage_eq_top (frames F).covers
  have hw : coeff U L = w :=
    actualRankOneFrame_pullback_transition (opens F) (frames F).frame f e (frames F).covers
  let : IsAffineHom b := inferInstance
  let : IsAffineHom f := MorphismProperty.pullback_fst (P := @IsAffineHom)
    F.prestable.projection b inferInstance
  intro y
  obtain ⟨d, hd, s, hs, hy⟩ := actualZariskiLinePowerSections_affineNonvanishingCover_pullback
    (opens F) (coeff (opens F) (frames F).frame) f h y
  let a := actualZariskiLinePowerSections_pullback (opens F)
    (coeff (opens F) (frames F).frame) f d s
  obtain ⟨t, ht⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq U hw.symm a
  let z := actualRankOnePowerSections_isoOfSheafIso U L (opens E) (frames E).frame
    (Iso.refl _) hu (frames E).covers d t
  have hZ : actualStableLogarithmicFiniteNonvanishing E z =
      actualZariskiLinePowerSections_nonvanishing U (coeff U L) t :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing U L (opens E) (frames E).frame
      (Iso.refl _) hu (frames E).covers t
  refine ⟨d, hd, z, ?_⟩
  change IsAffineOpen (actualStableLogarithmicFiniteNonvanishing E z) ∧
    y ∈ actualStableLogarithmicFiniteNonvanishing E z
  rw [hZ, ht]
  exact ⟨hs, hy⟩

end WP.AlgebraicGeometry.MarkedCurves
