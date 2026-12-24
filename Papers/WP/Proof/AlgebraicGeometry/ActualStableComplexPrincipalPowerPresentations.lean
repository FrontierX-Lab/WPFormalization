import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalFiniteProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformPencilSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFinitePencilFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteProjectivePowerReadoutCore

/-! Finite projective presentations of all high powers on one principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.MarkedCurves.FinitePencil

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2200000 in
-- The finite flat pencil and the readout use the same canonical logarithmic frames.
/-- A single principal neighbourhood of a point carries finite projective
presentations of every logarithmic power of degree at least two. -/
theorem exists_actualStableComplexPower_principalOpenUniformIdempotents
    {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hRange : 2 < 2 * g + n) (z : Spec (CommRingCat.of R)) :
    ∃ r : R, r ∉ z.asIdeal ∧
      ActualStablePowerPresentations
        (cartesianStableFamily F (Spec.algebraMap R (Localization.Away r))) 2 := by
  obtain ⟨r, hr, ρ, f, hfin, hf, _, _, _, _, _, _, _⟩ :=
    exists_actualStableComplexPrincipalFiniteProjection F hRange z
  let T := Localization.Away r
  let : Algebra ℚ T :=
    ((algebraMap R T).comp ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))).toAlgebra
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let A := actualStableLogarithmicFiniteFrames_arbitraryBase G
  let _ : IsFinite f := hfin
  let _ : Flat f := actualStableFinitePencil_flat G f hf
  refine ⟨r, hr, ?_⟩
  intro d hd
  obtain ⟨hFinite, hProjective, hUniversal⟩ :=
    actualStableFiniteFlatPencil_uniformLogarithmicSections G A hRange d hd f hf
  let _ := hFinite
  let _ := hProjective
  exact exists_actualStablePowerIdempotent_of_canonicalUniversalSections G d hUniversal

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
