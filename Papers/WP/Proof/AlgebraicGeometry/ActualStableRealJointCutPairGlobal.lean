import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOff

/-! The comparison scale descends from the finite support cover to the entire atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

theorem pair_scale_global (F : ClassicalFNCoordinates (D₁) 0)
    (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
    (J : Identification g (C₁)) (hJ : PairReads hr₁ J) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (i : Index (families hr₁)) (t : Fin n) (y : RealModel d₀),
      complexify d₀ y ∈ (source hr i).coordinates.domain → y ∈ smoothOpen hr₁ i →
        let s := (W₀ t).squared (sectionAt hr t) i y
        let m := pairMoment 0 t.succ (J.point hr₁ F O i y)
        (s < ε → m < a) ∧ (m < ε → s < a) := by
  filter_upwards [pair_scale hr F O J hJ ha] with ε hε i t y hy hs
  obtain ⟨b, u, _⟩ := (V₀).covers i _ hy
  let v := (V₀).piece b
  let z := (complexify d₀).symm u.1.val
  have hz : complexify d₀ z = u.1.val := (complexify d₀).apply_symm_apply _
  have hK : z ∈ v.realSupport := by
    change complexify d₀ z ∈ v.support
    rw [hz]
    exact u.1.property
  have ha : z ∈ smoothOpen hr₁ v.target := by
    refine ⟨((select hr).choose v.target).inside (v.inside hK), ?_⟩
    rw [hz]
    exact smooth_transfer u.2 hs.2
  have hm : J.point hr₁ F O i y = J.point hr₁ F O v.target z := by
    rw [J.point_eq hr₁ F O hs, J.point_eq hr₁ F O ha, J.classify, hz]
    exact ⟨u.2⟩
  let e := branchArrow S₀ i v hy (toFibre S₀ hy v.inside u)
  have he : (Y₀).arrow e y = z :=
    congrArg (complexify d₀).symm e.branch.maps_center
  have hw : (W₀ t).squared (sectionAt hr t) i y =
      (W₀ t).squared (sectionAt hr t) v.target z := by
    have hw := (W₀ t).invariant (sectionAt hr t) e y e.branch.center
    rw [he] at hw
    exact hw
  dsimp only
  rw [hm, hw]
  exact hε b t z hK ha

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
