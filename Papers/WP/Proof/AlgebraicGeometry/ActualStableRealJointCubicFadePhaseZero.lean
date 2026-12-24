import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePhase

/-! Discard an exact phase test at each finite height, including on the corners. -/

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

local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)


local notation "W₂" => heightWeight (hr := hr)

variable (H : Height (stable_succ hr)) (S : K.PatchList)

open Physical.Weak.RingFlux

theorem phase_test_zero (hS : K.FullBand S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ R : ℝ, 0 < R → Vanishing (K.phaseTest H S R s) := by
  have ha := K.positive
  have hb : 0 < a / 4 / 2 := by positivity
  filter_upwards [K.height_phase_off H S hS,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)] with s h hs hu R hR
  change 0 < s at hs
  change s < _ at hu
  let u := K.heightPhase H S R
  have hc : CompatibleOn (Y₀) (K.collar S) (fun i => Weak.df (u.val i)) := by
    intro e y hy hm
    simp only [Weak.df, u.chain (K.collar_open S) e y hy hm ((K.collar_change S e y hy).mp hm)]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  have hz : ∀ z, a / 4 ≤ z → deriv (rise s) z = 0 := fun z h => rise_last hs (by linarith)
  have ht := test_mass (Y₀) (W₁) (FiniteCover.exchange S₀ V₀ V₀) (K.collar S)
    (K.collar_change S) (K.collarClosed S).val (fun i => Weak.df (u.val i)) 0
    (K.collarClosed S).regular (fun i y hy => Differentials.exact (u.regular i y hy))
    (K.collarClosed S).change hc (fun _ _ _ _ => rfl)
    (K.heightCapTest H (3 * R) (deriv (rise s)))
    (fun i y hy => K.height_cap_smooth H _ (rise_first_smooth s) hz i hy.1.1)
    (h _ (by positivity)) (by
      intro e y hy hm
      have hm' := (K.collar_change S e y hy).mp hm
      rw [heightCapTest, heightCapTest, Set.indicator_of_mem hm.1.1,
        Set.indicator_of_mem hm'.1.1, heightWeight, heightWeight,
        small_height hr H e y hy hm.1.1, K.moment_change e y hy hm.1.1])
  exact ht

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
