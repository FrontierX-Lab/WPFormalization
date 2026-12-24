import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairGlobal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOff

/-! The angular and length corrections vanish outside the same collision tube. -/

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

theorem pair_profile (F : ClassicalFNCoordinates (D₁) 0)
    (O : OrbifoldMeasureCharts (P₁) F (M₁) (C₁) (ν₁))
    (J : Identification g (C₁)) (hJ : PairReads hr₁ J) {r : ℝ} (hr' : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ ε > 0, ε < r ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ a / 2 →
        ∀ (i : Index (families hr₁)) (t : Fin n) (y : RealModel d₀),
        complexify d₀ y ∈ (source hr i).coordinates.domain → y ∈ smoothOpen hr₁ i →
          let s := (W₀ t).squared (sectionAt hr t) i y
          let m := pairMoment 0 t.succ (J.point hr₁ F O i y)
          (s < ε → Surgery.correction a δ m = a - m ∧ Surgery.factor a δ m = 0) ∧
          (ε ≤ s → collisionAngular hr t ε i y = 0) ∧
          (r ≤ s → Surgery.correction a δ m = 0 ∧ Surgery.factor a δ m = 1) := by
  filter_upwards [pair_scale_global hr F O J hJ hr', self_mem_nhdsWithin] with a ha hpos
  have hp : 0 < a := hpos
  obtain ⟨ε, hen, he, hh⟩ := ((pair_scale_global hr F O J hJ (half_pos hp)).and
    ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')))).exists
  refine ⟨ε, he, hh, fun δ hδ hd i t y hy hs => ?_⟩
  refine ⟨fun h => correction_exact hδ ?_, fun h => collisionAngular_zero hr t he
    ((half_lt_self he).trans_le h), fun h => correction_zero hδ ?_⟩
  · have h' := (hen i t y hy hs).1 h
    exact (add_lt_add_of_lt_of_le h' hd).trans_eq (add_halves a)
  · exact le_of_not_gt fun hm => not_lt_of_ge h ((ha i t y hy hs).2 hm)

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
