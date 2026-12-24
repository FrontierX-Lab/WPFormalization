import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedPieces

/-! Classification of arrows by their actual projective parameter. -/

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

open Pieces
variable {i j : Index copies} {x y : Model 1}

def parameter (i : Index copies) (x : Model 1) : Point (X) := point x ≫ patch ℂ (which i)

theorem parameter_ground (i : Index copies) (hx : x ∈ locus) : parameter i x ≫ axis = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((coordinates (which i)).ground_eq hx)

def toModel (i : Index copies) (x : Model 1) :
    system.curve i x ≅ cartesianStableFamily (model) (parameter i x) :=
  (cartesianStableFamilyComposition (patch ℂ (which i)) (point x)).app (model)

theorem parameter_eq (hx : x ∈ locus) (hy : y ∈ locus) (a : system.curve i x ⟶ system.curve j y) :
    parameter i x = parameter j y :=
  FourChart.projective_unique _ _ ((parameter_ground i hx).trans (parameter_ground j hy).symm)
    ((toModel i x).inv ≫ a ≫ (toModel j y).hom)

def isoOfEq (h : parameter i x = parameter j y) : system.curve i x ⟶ system.curve j y :=
  (toModel i x).hom ≫ eqToHom (congrArg (cartesianStableFamily (model)) h) ≫ (toModel j y).inv

theorem rigid (i j : Index copies) (x y : Model 1) :
    Subsingleton (system.curve i x ⟶ system.curve j y) :=
  actualStableGenusZero_subsingleton (system.curve i x) (system.curve j y) (𝟙 _) (by decide)

theorem coordinate_unique (h : which i = which j) (hx : x ∈ locus) (hy : y ∈ locus)
    (a : system.curve i x ⟶ system.curve j y) : x = y := by
  have e := parameter_eq hx hy a
  unfold parameter at e
  rw [h] at e
  exact (coordinates (which j)).injOn hx hy ((cancel_mono _).mp e)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
