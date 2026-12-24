import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBase

/-! Exhaust the physical shell using only the ordinary Liouville density. -/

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

local notation "C" => Fin (Exists.choose (finite hr))

def chartMoment (hp : 2 < 2 * g + n) (t : Fin n) (a : ℝ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range (WP.dimension g (n + 1)),
    (∫ x, f x * baseWeight j x) * volumeCoeff hp t a j

set_option maxHeartbeats 1200000 in
-- Absorb all moment factors into continuous scalar tests in the same strip.
theorem base_read (hc : K.commonSweeps) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : OnStrip (a / d₀ / 4) f) :
    readsMass (K.baseLayer f) (chartMoment hr t a f) := by
  have hd : 2 ≤ (d₀ : ℝ) := by
    have h := K.stable
    unfold WP.dimension
    norm_cast
    omega
  have hs' : OnStrip (a / 2) f := by
    obtain ⟨u,v,hu,hv,he⟩ := hs
    have hq : a / d₀ ≤ a / 2 := div_le_div_of_nonneg_left K.positive.le (by norm_num) hd
    exact ⟨u,v,hu,hv.trans_le (by linarith [K.positive]),he⟩
  have h (j : ℕ) (hj : j ∈ Finset.range d₀) :
      readsMass (K.frozenBend (fun x => f x * baseWeight j x) j)
        ((∫ x, f x * baseWeight j x) * volumeCoeff hr t a j) := by
    obtain ⟨u,v,hu,hv,he⟩ := hs
    refine K.frozen_read hc (hf.mul (base_continuous j))
      ⟨u,v,hu,hv,?_⟩ (Finset.mem_range.mp hj)
    exact fun x hx => by rw [Pi.mul_apply,he x hx,zero_mul]
  have e := readsMass.combine (Finset.range d₀) (fun _ => 1)
    (fun j => K.frozenBend (fun x => f x * baseWeight j x) j)
    (fun j => (∫ x, f x * baseWeight j x) * volumeCoeff hr t a j)
    h (G := K.baseLayer f) (K.base_expand hs')
  simpa only [one_mul,chartMoment] using e

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
