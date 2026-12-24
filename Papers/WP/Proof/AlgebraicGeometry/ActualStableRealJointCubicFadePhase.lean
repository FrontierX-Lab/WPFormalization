import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand

/-! Use a larger height for the moment test so its edge misses the phase correction. -/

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

def heightPhase (R : ℝ) : TestField (Y₀) (K.collar S) where
  val i x := (W₂) H R i x * K.globalShift S i x
  regular _ _ hx := (height_smooth H R hx.1.1).mul (K.globalShift_smooth S hx.2)
  change e y hy hm := by
    rw [heightWeight, heightWeight, small_height hr H e y hy hm.1.1,
      K.globalShift_change S e hy]

theorem height_phase_off (hS : K.FullBand S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ R : ℝ, 0 < R → ∀ i, ∀ y ∈ (Y₀).chart i,
      y ∉ K.collar S i → K.heightCapTest H R (deriv (rise s)) i =ᶠ[𝓝 y] 0 := by
  obtain ⟨r,hp,hc⟩ := hS.2
  have ha := K.positive
  have hb : 0 < min r (a / 4) / 2 := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hb)] with s hs hu R hR i y hy hn
  change 0 < s at hs
  change s < _ at hu
  have hr' : 2 * s < min r (a / 4) := by linarith
  by_cases h : y ∈ interior hr i
  · have hw : ∀ᶠ z in 𝓝 y, 2 * s ≤ K.moment i z := by
      by_cases hd : y ∈ K.strip i
      · have hm : r ≤ K.moment i y :=
          le_of_not_gt fun hl => hn ⟨hd,(hc i y h hl).1⟩
        exact (K.strip_smooth i hd).continuousAt.eventually
          (le_mem_nhds ((lt_min_iff.mp hr').1.trans_le hm))
      exact (K.off_strip i h hd).mono fun _ hz => (lt_min_iff.mp hr').2.le.trans hz
    filter_upwards [K.height_cap_germ H R (deriv (rise s)) i h,hw] with z hz hv
    rw [hz,Pi.mul_apply, Function.comp_apply, rise_last hs hv, mul_zero, Pi.zero_apply]
  exact K.height_cap_off H R hR _ i hy h

def phaseTest (R s : ℝ) (l : C) (y : V) :=
  (W₁).weight l y * normal ((Q₁) (i₀ l)) (Weak.df ((K.heightPhase H S R).val (i₀ l)))
    0 (K.heightCapTest H (3 * R) (deriv (rise s)) (i₀ l)) y

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
