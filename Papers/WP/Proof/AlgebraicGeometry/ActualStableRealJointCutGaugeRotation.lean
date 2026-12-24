import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeBalance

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

def moment (i : J₀) := pairMoment 0 t.succ ∘ K.projection i
def connection (i : J₀) (x : V) := (K.atlas.forms (K.projection i) x).1
def bending (i : J₀) (x : V) := (K.atlas.forms (K.projection i) x).2

theorem regular_turn (i : J₀) {x : V} (hx : x ∈ smoothOpen hr₁ i)
    (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0) :
    Turns a (K.moment i) (K.connection i) (K.bending i) (K.N.metrics.curvature 0 i x) x := by
  obtain ⟨m,hm,he⟩ := (K.plots i x hx).1
  have hv : ∀ᶠ z in 𝓝 x, K.projection i z = forgetMarking (P₁) 0 (m z) := by
    filter_upwards [(smooth_open hr₁ i).eventually_mem hx,he] with z hz h
    obtain ⟨_,h⟩ := h
    exact (K.J.point_eq hr₁ (sectionFN (F₁) K.waist) K.O hz).trans h
  have hp := (Fin.succ_ne_zero t).symm
  refine active_turns hr₁ K.stable hp K.small (m := m)
    (hv.mono fun _ hz => congrArg (pairMoment 0 t.succ) hz)
    ((K.plots i x hx).2 m hm he (Nat.succ_pos _)) hn ?_
  exact fun hy => (K.atlas.forms_turn K.stable hp hm hv hy).2.2

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
