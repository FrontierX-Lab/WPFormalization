import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMeasured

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

def projection := K.J.point hr₁ (sectionFN (F₁) K.waist) K.O

def primitive (j : ℕ) (i : J₀) :=
  circle a (pairMoment 0 t.succ ∘ K.projection i) (K.δ i j)
    (fun y => (K.atlas.forms (K.projection i) y).1)

def correctionForm (j : ℕ) (i : J₀) :=
  turn a (pairMoment 0 t.succ ∘ K.projection i) (K.δ i j)
    (fun y => (K.atlas.forms (K.projection i) y).1)
    (fun y => (K.atlas.forms (K.projection i) y).2)

def difference (ε : ℝ) (j : ℕ) := residual hr t a ε (K.primitive j)
def changeForm (ε : ℝ) (j : ℕ) := remainderForm hr t a ε (K.correctionForm j)

theorem difference_pair (ε : ℝ) (j : ℕ) :
    WeakPair hr (K.difference ε j) (K.changeForm ε j) := by
  have h := cut_overlap hr K.waist K.J K.O K.plots K.stable
    (Fin.succ_ne_zero t).symm K.small K.atlas K.widths j
  exact subtract_pair hr t a ε (K.primitive j) (K.correctionForm j)
    (fun e _ hx hs => (h e hx hs).1) (fun e _ hx hs => (h e hx hs).2)
    (chart_cut_weak hr K.waist K.J K.O K.plots K.stable
      (Fin.succ_ne_zero t).symm K.small K.atlas K.widths j)

theorem corrected_eq (ε : ℝ) (j : ℕ) :
    regularPart hr K.N t a ε + K.changeForm ε j =
      K.N.metrics.curvature 0 + K.correctionForm j := by
  funext i x
  exact restore_pair hr K.N t a ε (K.correctionForm j) i x

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
