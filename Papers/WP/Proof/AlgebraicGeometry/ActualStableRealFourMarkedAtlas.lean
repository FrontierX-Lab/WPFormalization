import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCotangent

/-! The ordered projective family itself is a single chart atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

def projective (_ : Unit) : Family 0 4 where
  base := X
  noetherian := by
    let _ := originalProjectiveLine_smooth ℂ
    exact LocallyOfFiniteType.isLocallyNoetherian (axis)
  «ground» := axis
  family := model

instance projectiveFinite (i : Unit) : LocallyOfFiniteType (projective i).ground := by
  let _ := originalProjectiveLine_smooth ℂ
  change LocallyOfFiniteType (axis)
  infer_instance

theorem projective_atlas : chartAtlas projective := by
  intro F
  obtain ⟨Y, ⟨e⟩, hi⟩ := FourChart.projective_representation F.ground F.family
  refine ⟨fun _ => Y.left, fun _ => MarkedChartSpan.represented e,
    fun _ => MarkedChartSpan.represented_universal e, ?_, ?_⟩
  · intro i
    change Etale (Y.hom ≫ pullback.fst F.ground (axis))
    infer_instance
  intro x
  obtain ⟨z,hz⟩ := (show Surjective (Y.hom ≫ pullback.fst F.ground (axis)) from
    inferInstance).1 x
  exact ⟨(), z, hz⟩

def comparisons (P : Pieces projective 1) : P.Pairs :=
  P.pairs projective_atlas (by decide)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
