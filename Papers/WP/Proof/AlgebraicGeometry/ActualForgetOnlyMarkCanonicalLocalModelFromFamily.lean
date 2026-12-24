import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalContraction

/-! The local canonical image and comparison of the original stable family,
using finite affine frames obtained from that family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev frames := actualStableCanonicalFiniteFrames_arbitraryBase F
private abbrev O (i : Fin (frames F).size) := ((frames F).opens i).val
private abbrev a := (frames F).frame
private abbrev u (i j : Fin (frames F).size) :
    Γ(F.prestable.curve, O F i ⊓ O F j) := actualOpenFrameTransition (O F) (a F) i j
private abbrev comparison := actualAffineSectionProj_generatedMap (O F) (u F)
  F.prestable.projection (fun i j => (actualOpenFrameTransition (O F) (a F) i j).isUnit)

/-- The actual closed image of the original canonical-section comparison. -/
def actualForgetOnlyMarkCanonicalLocalImage : Scheme.{0} := (comparison F).image

/-- The original canonical image's structure morphism over the original base. -/
def actualForgetOnlyMarkCanonicalLocalProjection :
    actualForgetOnlyMarkCanonicalLocalImage F ⟶ Spec (CommRingCat.of R) :=
  (comparison F).imageι ≫
    gradedProjToCoefficients (actualAffineSectionRing_grade F.prestable.projection (O F) (u F))

/-- The original comparison to the canonical image, using the family's own frames. -/
def actualForgetOnlyMarkCanonicalLocalMap (hRange : 2 < 2 * g) :
    F.prestable.curve ⟶ actualForgetOnlyMarkCanonicalLocalImage F :=
  actualForgetOnlyMarkCanonical_globalImageMap F (O F) (a F) (frames F).covers
    (fun i => ((frames F).opens i).property) hRange

/-- The original canonical image over a Noetherian local complex base is
proper, geometrically connected, and has geometric dimension at most one.
The original family maps properly and surjectively to this image over the same base. -/
theorem actualForgetOnlyMarkCanonicalLocalModelFromFamily (hRange : 2 < 2 * g) :
    let c := actualForgetOnlyMarkCanonicalLocalMap F hRange
    let p := actualForgetOnlyMarkCanonicalLocalProjection F
    IsProper c ∧ Surjective c ∧ c ≫ p = F.prestable.projection ∧ IsProper p ∧
      GeometricallyConnected p ∧ ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of R)), topologicalKrullDim ↥(pullback p y) ≤ 1 := by
  obtain ⟨hProper, hSurj, hOver, hProperBase⟩ :=
    actualForgetOnlyMarkCanonical_localImage_properSurjective_over F (O F) (a F) (frames F).covers
      (fun i => ((frames F).opens i).property) hRange
  refine ⟨hProper, hSurj, hOver, hProperBase, ?_, ?_⟩
  · exact actualForgetOnlyMarkCanonical_localImage_geometricallyConnected F (O F) (a F)
      (frames F).covers (fun i => ((frames F).opens i).property) hRange
  · intro K _ y
    exact (actualForgetOnlyMarkCanonical_localImage_geometricFibre F (O F) (a F)
      (frames F).covers (fun i => ((frames F).opens i).property) hRange K y).2

end WP.AlgebraicGeometry.MarkedCurves
