import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowEquations

/-! Lifts of actual motions in complex coordinates. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)
local notation "A" y:max => above (hr := h) (j := i) (x := y)


theorem plane_lift {x : V} (hx : x ∈ smoothOpen h i) [Smooth (Y₀ x).prestable.projection]
    (E : Cₛ ≃ₜ Surface h (Y₀ x)) (F : ℍ ≃ₜ ℍ) (b : ℍ) (L : V → ℍ ≃ₜ ℍ)
    (T : V → SL₂) (hT : ∀ y, T y • L y (F.symm b) = UpperHalfPlane.I)
    (G : Y → Surface h (Y₀ x) → Point X₀)
    (ht : ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y₀ y).prestable.projection)
      (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)), BasedPlane h (Y₀ y) (E.trans J) (L y) ∧
      ∀ u, (A(c₀ y)) (J u) = G (c₀ y) u) :
    PlaneLift G (plane h (Y₀ x) E F b.toSL2R)
      (fun y => diskMove b.toSL2R (T ((c₀).symm y)) F (L ((c₀).symm y))) := by
  unfold PlaneLift
  have hm : map (c₀) (𝓝 x) = 𝓝 (c₀ x) := (c₀).toHomeomorph.map_nhds_eq x
  rw [← hm, eventually_map]
  filter_upwards [ht, (c₀).continuous.continuousAt.eventually
    ((domains h i).coordinates.isOpen.eventually_mem hx.1)] with y hy hy'
  obtain ⟨hs,J,hb,hJ⟩ := hy
  obtain ⟨u,hu⟩ := diskMove_homeo b.toSL2R (T y) F (L y)
  rw [(c₀).symm_apply_apply]
  refine ⟨diskMove_zero _ _ _ _ b.toSL2R_smul_I (hT y), ⟨u,fun z => (hu z).symm⟩,
    hs,E.trans J,L y,(T y)⁻¹,hy',hb,?_⟩
  intro z
  have he : diskLift (T y)⁻¹ (diskMove b.toSL2R (T y) F (L y) z) =
      L y (F.symm (diskLift b.toSL2R z)) := diskLift_read _ _
  change G (c₀ y) _ = (A(c₀ y)) (J (E (π₀ ((L y).symm
    (diskLift (T y)⁻¹ (diskMove b.toSL2R (T y) F (L y) z))))))
  rw [he,(L y).symm_apply_apply]; exact (hJ _).symm

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
