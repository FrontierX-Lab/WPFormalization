import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBalanced
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBandLimit

/-! Read the actual signed integral after removing the exact phase at finite height. -/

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

def balancedIntegral (ε s R : ℝ) :=
  ∑ l, ∫ y, K.balancedBand H S R ε s l y

theorem balanced_band_read (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (hS : K.FullBand S) (ε : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ᶠ R in atTop,
      (∀ l, Integrable (K.balancedBand H S R ε s l)) ∧
        K.balancedIntegral H S ε s R = K.bandIntegral H ε s R) ∧
      Tendsto (K.balancedIntegral H S ε s) atTop (𝓝 (K.bandReading H ε s)) := by
  have ha := K.positive
  have hp : 0 < a / 4 / 2 := by positivity
  filter_upwards [K.phase_test_zero H S hS,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with s h hs hu
  change s < _ at hu
  have hh := K.band_height_limit H hN hb ε hs (by linarith)
  have he : ∀ᶠ R in atTop, (∀ l, Integrable (K.balancedBand H S R ε s l)) ∧
      K.balancedIntegral H S ε s R = K.bandIntegral H ε s R := by
    filter_upwards [hh.1,eventually_gt_atTop (0 : ℝ)] with R hR hR'
    obtain ⟨hi,hz⟩ := h R hR'
    refine ⟨fun l => (hR l).add (hi l), ?_⟩
    unfold balancedIntegral balancedBand bandIntegral
    simp_rw [fun l => integral_add (hR l) (hi l)]
    rw [Finset.sum_add_distrib,hz,add_zero]
  refine ⟨he,?_⟩
  rw [bandReading, hh.2.limUnder_eq]
  exact hh.2.congr' (he.mono fun _ hR => hR.2.symm)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
