import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedPatches
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! Frame the actual conormals of the projective family on all three patches. -/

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

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

open WP.Geometry.SectionConormal

def frame (i : Fin 3) (m : Fin 4) :
    unit (A) ≅ markedCotangent (cartesianStableFamily (model) (patch ℂ i)) m :=
  let _ := stableMarkedCotangent_baseChangeMap_isIso (model) (patch ℂ i) m
  (GlobalConormal.psi_chartFrame ℂ i m).symm ≪≫
    asIso (stableMarkedCotangent_baseChangeMap (model) (patch ℂ i) m)

def system : Pieces copies 1 := fun i => {
  B := A
  affine := inferInstance
  j := patch ℂ (which i)
  immersion := inferInstance
  coordinates := coordinates (which i)
  x := (coordinates (which i)).read (center i)
  mem := (read_point (which i) (center i) (center_ground i)).1
  center := by
    change point _ ≫ patch ℂ (which i) = _
    rw [(read_point (which i) (center i) (center_ground i)).2]
    exact center_over i
  frames := frame (which i) }

def arrows : system.Pairs := system.pairs copies_atlas (by decide)

theorem chart_domain (i : Index copies) : (system i).coordinates.domain = locus := rfl

theorem project_point (i : Index copies) (x : Model 1) :
    (system i).coordinates.point x ≫ (system i).j = point x ≫ patch ℂ (which i) := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
