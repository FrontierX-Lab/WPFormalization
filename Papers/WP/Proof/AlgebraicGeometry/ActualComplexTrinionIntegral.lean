import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableKnownDimensionPresentation

/-! The de Rham pairing of the algebraic trinion atlas has the fundamental degree one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {ι : Type} {Y : ι → Family 0 3}
    [∀ i, SmoothOfRelativeDimension (dimension 0 3) (Y i).ground]
    (hY : StableMarkedFamilyOver.chartAtlas Y)

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring uses instances on each closed-form quotient.
private theorem unit_component {I A : Type}
    (C : OpenSmoothChartArrows I A (RealModel 0)) :
    DirectSum.component ℝ ℕ C.evenClass 0 (1 : C.evenCohomologyRing) =
      C.quotientWedgeUnit := by
  change DirectSum.component ℝ ℕ C.evenClass 0
    (DirectSum.lof ℝ ℕ C.evenClass 0 C.quotientWedgeUnit) = _
  exact DirectSum.component.lof_self ℝ 0 _

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring uses instances on each closed-form quotient.
theorem trinion_integral_one [CompactSpace (pieces Y (dimension 0 3)).Orbits] :
    evenIntegral hY (by decide) 1 = 1 := by
  let P := pieces Y (dimension 0 3)
  let R := P.pairs hY (by decide)
  let U := Pieces.compactCover R
  let C := Pieces.realDiagram R
  obtain ⟨i,_,_⟩ := (presentation hY (by decide)).covers
    (originalRelativeTrinionStableFamily (𝟙 ground))
  change U.pair R (DirectSum.component ℝ ℕ C.evenClass 0 (1 : C.evenCohomologyRing)) = 1
  exact (congrArg (U.pair R) (unit_component C)).trans (U.trinion_one R i)

open AtlasDimension

def trinionIntegral :
    trinion_presentation.C.evenCohomologyRing →ₗ[ℝ] ℝ := by
  let r : 2 < 2 * 0 + 3 := by decide
  let Y := (Expected.trinion.atlas r).choose_spec.choose
  have hd : ∀ i, SmoothOfRelativeDimension (dimension 0 3) (Y i).ground :=
    (Expected.trinion.atlas r).choose_spec.choose_spec.1
  have ha : StableMarkedFamilyOver.chartAtlas Y := fun X =>
    (Expected.trinion.atlas r).choose_spec.choose_spec.2 X.ground X.family
  have hc : CompactSpace (pieces Y (dimension 0 3)).Orbits :=
    Pieces.trinion_compact _
  exact evenIntegral ha r

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring uses instances on each closed-form quotient.
theorem trinionIntegral_one : trinionIntegral 1 = 1 := by
  let r : 2 < 2 * 0 + 3 := by decide
  let Y := (Expected.trinion.atlas r).choose_spec.choose
  have hd : ∀ i, SmoothOfRelativeDimension (dimension 0 3) (Y i).ground :=
    (Expected.trinion.atlas r).choose_spec.choose_spec.1
  have ha : StableMarkedFamilyOver.chartAtlas Y := fun X =>
    (Expected.trinion.atlas r).choose_spec.choose_spec.2 X.ground X.family
  have hc : CompactSpace (pieces Y (dimension 0 3)).Orbits :=
    Pieces.trinion_compact _
  exact trinion_integral_one ha

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
