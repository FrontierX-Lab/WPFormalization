import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSectionVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTransverseMeasured
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortMeasuredWind

/-! Identify the remaining integral on a fixed band of regular values of the actual moment. -/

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

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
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

open Physical.Boundary

open Set WP.V5.Local.WeilPetersson Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 960000 in
-- Convert the retained mass to the orbit threshold on the twice enlarged family.
theorem section_cut_iff :
    (∀ x : ℝ, 0 ≤ x →
      (actualWPModuliMeasure g (n + 1) (Function.update 0 0 x) univ).toReal =
        boundaryValue g (n + 1) (Function.update 0 0 x)) ↔
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ K : MeasuredCut hr₁ 0 (R ^ 2 / 2),
      ActualReflection (stable_succ hr₁) K.J ∧ K.Winding ∧
      K.atlas.Transverse (stable_succ hr₁) ∧
      Tendsto K.sectionIntegral atTop
        (𝓝 (capVolume hr₁ 0 0 0 - capVolume hr₁ 0 0 (R ^ 2 / 2))) := by
  rw [← ShortExit.cut_iff hr₁ 0]
  simp_rw [outside_actual hr 0]
  constructor
  · intro h
    have hr' : 0 < turnRadius / 2 := half_pos turnRadius_pos
    filter_upwards [h,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr')] with R hR h₀ h₁
    change 0 < R at h₀
    change R < turnRadius / 2 at h₁
    have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
    obtain ⟨K,hK,hT⟩ := measured_transverse hr₁ (by simpa using hr) 0
      (show 0 < R ^ 2 / 2 by positivity) he
    exact ⟨K,hK,K.winding hK,hT,(K.section_iff hK hT).mp hR⟩
  intro h
  filter_upwards [h] with R hR
  obtain ⟨K,hK,_,hT,h⟩ := hR
  exact (K.section_iff hK hT).mpr h

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
