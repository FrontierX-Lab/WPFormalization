import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTransverseThreshold
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMeasured
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSequence

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

set_option maxHeartbeats 1300000 in
-- Match the same dependent systems of charts, radii, and weight functions.
theorem measured_transverse (hs : 2 < 2 * g + (n - 1)) (t : Fin n)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ (turnRadius / 2) ^ 2 / 2) :
    ∃ K : MeasuredCut hr t a, ActualReflection hr₁ K.J ∧ K.atlas.Transverse hr₁ := by
  obtain ⟨σ,hσ,J,N,O,hj,hb,hE,hrd,_,⟨H,hH⟩,ht⟩ := transverse_threshold hr
  obtain ⟨A,hA,δ,hd,hi,hl⟩ := ht hs 0 t.succ (Fin.succ_ne_zero _).symm a ha hu
  exact ⟨⟨hs,ha,hu,σ,hσ,J,N,O,hj,hb,hrd,H,hH,A,δ,hd,hi,hl⟩,hE,hA⟩

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
