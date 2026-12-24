import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCombine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendProbe

/-! Read each coefficient of the frozen density using only measured positive levels. -/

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

def frozenBend (f : ℝ → ℝ) (j : ℕ) :=
  K.monitor f (fun Q T θ ξ => bendCoeff Q T θ ξ j)

def volumeCoeff (hp : 2 < 2 * g + n) (t : Fin n) (a : ℝ) (j : ℕ) :=
  ∑ i : Fin (WP.dimension g (n + 1)), probeWeight a j i * deficit hp t (positiveNode a i)

set_option maxHeartbeats 1400000 in
-- Interpolate inside the indicator before integrating the signed density.
theorem frozen_sample (f : ℝ → ℝ) {j : ℕ} (hj : j < d₀) (k : ℕ) (l : C) (y : V) :
    K.frozenBend f j k l y = ∑ i : Fin d₀, probeWeight a j i *
      K.sweep f (positiveNode a i) k l y := by
  unfold frozenBend sweep monitor
  dsimp only
  by_cases hy : y ∈ interior hr ((W₁).chart l)
  · simp only [Set.indicator_of_mem hy]
    rw [← probe_flux K.positive _ _ _ _ hj,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Set.indicator_of_notMem hy,mul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 1200000 in
-- All samples use the same test and the same exhaustion.
theorem frozen_read (hc : K.commonSweeps) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : OnStrip (a / d₀ / 4) f) {j : ℕ} (hj : j < d₀) :
    readsMass (K.frozenBend f j) ((∫ x, f x) * volumeCoeff hr t a j) := by
  have h (i : Fin d₀) : readsMass (K.sweep f (positiveNode a i))
      ((∫ x, f x) * deficit hr t (positiveNode a i)) := by
    obtain ⟨hp,hl,hu⟩ := positiveNode_bounds K.positive i
    obtain ⟨u,v,hu',hv,h⟩ := hs
    exact hc _ hp hu f hf ⟨u,v,hu',hv.trans_le (by gcongr),h⟩
  have e := readsMass.combine Finset.univ (probeWeight a j)
    (fun i : Fin d₀ => K.sweep f (positiveNode a i))
    (fun i => (∫ x, f x) * deficit hr t (positiveNode a i))
    (fun i _ => h i) (G := K.frozenBend f j) (K.frozen_sample f hj)
  convert e using 1
  rw [volumeCoeff,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
