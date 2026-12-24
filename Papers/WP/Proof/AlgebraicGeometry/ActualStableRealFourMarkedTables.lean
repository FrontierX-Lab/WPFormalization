import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCommonValue

/-! The coordinate and frame table for the zeroth marking on the triple intersection. -/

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

open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.SectionConormal
open Pieces
variable {i j : Index copies} {x y : Model 1}

local notation "J" => Scheme.Modules.pullbackComp
local notation "morph" => commonToLine ℂ
local notation "piece" => GlobalConormal.commonBaseMap ℂ
local notation "K₀" => ThreePatchBase.Common ℂ

open SmoothParameterChanges

local notation "B" => SmoothParameterChanges.BaseRing ℂ


def baseValue (z : Point (K₀)) := ev z (SmoothBaseP1.parameter ℂ)

def ratio (z : Point (K₀)) (k : Fin 3) :=
  complexPointEval z (ratioUnit ℂ k 0).val

theorem ratio_live (z : Point (K₀)) (k : Fin 3) : ratio z k ≠ 0 :=
  ((ratioUnit ℂ k 0).isUnit.map (complexPointEval z)).ne_zero

theorem ratio_table (z : Point (K₀)) (k : Fin 3) :
    ratio z k = ![1, baseValue z, -1] k := by
  rw [ratio,ratioUnit_named]
  change complexPointEval z ((Scheme.ΓSpecIso (CommRingCat.of (B))).inv
    (coefficientUnits ℂ k 0).val) = _
  rw [ev_regular]
  fin_cases k
  · exact map_one (ev z)
  · exact congrArg (ev z) (parameterValue_isUnit ℂ 0).unit_spec
  · change ev z (-1) = -1
    rw [map_neg,map_one]

theorem base_live (z : Point (K₀)) : baseValue z ≠ 0 := by
  simpa [ratio_table] using ratio_live z 1

theorem coordinate_table (z : Point (K₀)) (k : Fin 3) :
    ev z (parameterValue ℂ k) = ![baseValue z, (baseValue z)⁻¹, 1 - baseValue z] k := by
  fin_cases k
  · rfl
  · change ev z (↑(SmoothBaseP1.parameterUnit ℂ)⁻¹) = _
    change _ = (ev z (SmoothBaseP1.parameter ℂ))⁻¹
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    change ev z (↑(SmoothBaseP1.parameterUnit ℂ)⁻¹ * ↑(SmoothBaseP1.parameterUnit ℂ)) = _
    rw [Units.inv_mul,map_one]
  · simp [parameterValue,baseValue]

theorem scalar_ratio (a : system.curve i x ⟶ system.curve j y)
    (z : Point (K₀)) (hx : z ≫ piece (which i) = point x) (hy : z ≫ piece (which j) = point y) :
    scalarOf a 0 * ratio z (which j) = ratio z (which i) := by
  rw [overlap_coefficient a 0 z hx hy, all_matching_units,ratio,ratio,← map_mul,← Units.val_mul,
    inv_mul_cancel_right]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
