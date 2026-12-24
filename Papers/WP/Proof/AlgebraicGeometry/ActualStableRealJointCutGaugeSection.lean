import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeBarrier
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeFrozen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSectionLimit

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

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

def sectionIntegral (k : ℕ) :=
  a * stripMass (a / 4) (fun l => K.moment ((W₁).chart l))
    (sectionMass (W₁) K.strip K.moment (K.barrier k) (Q₁) (K.atLevel a)
      K.bending K.connection)

theorem section_weight (j k : ℕ) :
    sectionMass (W₁) K.strip K.moment (K.barrier k) (Q₁) ((Q₁) + K.correctionForm j)
      K.bending K.connection =
    sectionMass (W₁) K.strip K.moment (K.barrier k) (Q₁) (K.atLevel a)
      K.bending K.connection := by
  funext l
  exact K.strip_frozen_weight j _ _ _

set_option maxHeartbeats 1400000 in
-- Use the same trace partition and the same measured fields in the two limits.
theorem section_limit (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (j : ℕ) :
    Tendsto K.sectionIntegral atTop
      (𝓝 (capVolume hr t 0 0 - totalDensity hr ((Q₁) + K.correctionForm j))) := by
  have h := K.primitive_pair j
  have hh := mass_section_limit (Y₀) (W₁) (FiniteCover.exchange S₀ V₀ V₀)
    (interior hr) (interior_on_arrow hr) (Q₁) (K.primitive j) (K.correctionForm j)
    (fun i _ hx => scalar_closed hr K.N i hx.2) h.2.2 (scalar_compatible hr K.N K.height)
    h.1 h.2.1 K.strip (fun _ _ hy => hy.1) (show 0 < a / 4 by have := K.positive; positivity)
    K.moment (interior_open hr) (small_full hr) (fun i _ => K.strip_smooth i)
    (fun i _ => K.off_strip i) K.strip_open K.strip_change (fun _ => K.moment_measurable _)
    (fun i _ => K.moment_pos i) K.moment_change K.connection K.bending
    (fun i _ => K.strip_pair i) K.strip_fields.1 K.strip_fields.2
    (fun s => a - s) (continuous_const.sub continuous_id)
    (fun i _ => K.strip_direction j i) K.barrier (K.dense_barrier hK hT j)
    K.uncut_mass.1 (K.mass.1 j)
  rw [← K.uncut_mass.2]
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  rw [K.section_weight,sub_zero]
  rfl

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
