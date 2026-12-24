import Papers.WP.Proof.AlgebraicGeometry.ActualAffineBaseFieldFibreFromLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineBaseFlatFromLocalizations
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageFlatMarkedRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalFlatReduced

/-! The affine canonical image has the same geometry on every localization as the
canonical image constructed over the local ring using its own frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev O (i : Fin D.size) : F.prestable.curve.Opens := (D.opens i).val
private abbrev u (i j : Fin D.size) : Γ(F.prestable.curve, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev q := F.prestable.projection
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev p := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (q F) (O F D) (u F D))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4700000 in
-- The local model supplies both assertions on the same Cartesian square.
private theorem atMaximal (h : 2 < 2 * g) (m : Ideal R) [m.IsMaximal] :
    let z := pullback.snd (p F D) (Spec.algebraMap R (Localization.AtPrime m))
    Flat z ∧ GeometricallyReduced z := by
  let T := Localization.AtPrime m
  let _ : Algebra ℂ T := ((algebraMap R T).comp (algebraMap ℂ R)).toAlgebra
  let y := Spec.algebraMap R T
  let J := cartesianStableFamily F y
  let E := actualStableCanonicalFiniteFrames_arbitraryBase J
  obtain ⟨_, H, _⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange F D E h
  have hS : H.isoPullback.hom ≫ pullback.snd (p F D) y = p J E := H.isoPullback_hom_snd
  have facts := actualForgetOnlyMarkCanonicalLocalProjection_flatReduced J h
  have hF : Flat (p J E) := facts.1
  have hR : geometrically IsReduced (p J E) := facts.2.geometrically_isReduced
  rw [← hS, MorphismProperty.cancel_left_of_respectsIso (P := @Flat)] at hF
  rw [← hS, MorphismProperty.cancel_left_of_respectsIso (P := geometrically IsReduced)] at hR
  exact ⟨hF, ⟨hR⟩⟩

/-- Flatness and geometric reducedness for the original canonical contraction over
any Noetherian affine complex base. No local ring or choice of residue field is needed. -/
theorem actualForgetOnlyMarkCanonicalAffine_flatReduced (h : 2 < 2 * g) :
    Flat (p F D) ∧ GeometricallyReduced (p F D) := by
  constructor
  · apply actualAffineBase_flat_of_localizations (p F D)
    intro m hm
    exact (atMaximal F D h m).1
  · apply actualAffineBase_geometricallyReduced_of_localizations (p F D)
    intro m hm
    exact (atMaximal F D h m).2

end WP.AlgebraicGeometry.MarkedCurves
