import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePrimitive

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

def atLevel (b : ℝ) (i : J₀) :=
  frozen (K.N.metrics.curvature 0 i) (K.bending i) (K.connection i) (K.moment i) b

theorem strip_frozen (j : ℕ) (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    B₂ j i x = K.atLevel a i x := by
  obtain ⟨hp,hd,_⟩ := K.widths.2.1 i x hx.1.2 j
  have ht : K.moment i x + K.δ i j x < a := by linarith [hx.2]
  change (Ω₁ i x) + (correction a (K.δ i j x) (K.moment i x) • K.bending i x +
    realModelOneWedge (K.slope j i x) (K.connection i x)) = _
  rw [(correction_exact hp ht).1,(K.strip_slope j i hx).1,add_comm (_ • K.bending i x)]
  rfl

theorem strip_frozen_weight (j : ℕ) (i : J₀) (χ w : V → ℝ) :
    stripWeight (K.strip i) (K.moment i) χ w (K.atLevel 0 i)
      ((K.N.metrics.curvature 0 + K.correctionForm j) i) (K.connection i) =
    stripWeight (K.strip i) (K.moment i) χ w (K.atLevel 0 i)
      (K.atLevel a i) (K.connection i) := by
  funext x
  by_cases hx : x ∈ K.strip i
  · rw [stripWeight,stripWeight,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      K.strip_frozen j i hx]
  rw [stripWeight,stripWeight,Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
