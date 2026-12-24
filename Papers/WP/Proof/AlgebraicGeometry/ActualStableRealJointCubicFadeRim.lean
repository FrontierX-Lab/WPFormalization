import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePolar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapRegular

/-! Control the derivative of the partition on its actual compact support. -/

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

open Physical.Boundary
local notation "I" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W" b:max => Cutoff.realSupport (FiniteCover.piece V₀ b)

variable (l : Fin (Exists.choose (finite hr)))

local notation "w" => Cutoff.realWeight (FiniteCover.normalized S₀ V₀ l)
local notation "θ" e:max y:max => a⁻¹ • K.chartCorrection e (I l) y


def atRim (ε δ : ℝ) (x : V) (Q : Alt d₀ 2) :=
  w x * bendLinear Q (θ ε x) (fderiv ℝ (K.radialCut δ (I l)) x)
    (-(localized hr t ε).curvature.val (I l) x)

def inCore (ε : ℝ) (x : V) (Q : Alt d₀ 2) :=
  bendLinear Q (θ ε x) (fderiv ℝ w x) (-(localized hr t ε).curvature.val (I l) x) +
    w x * capSquare Q ((localized hr t ε).curvature.val (I l) x)

theorem rim_off (ε δ : ℝ) (x : V) (hx : x ∉ W l) (Q : Alt d₀ 2) :
    K.atRim l ε δ x Q = 0 := by
  have hw : w x = 0 := by
    by_contra h
    exact hx (((V₀).normalized S₀ l).supportReal h)
  rw [atRim,hw,zero_mul]

theorem core_off_weight (ε : ℝ) (x : V) (hx : x ∉ W l) (Q : Alt d₀ 2) :
    K.inCore l ε x Q = 0 := by
  have hn : x ∉ tsupport w := fun h => hx (((V₀).normalized S₀ l).tsupportReal h)
  have hw := notMem_tsupport_iff_eventuallyEq.mp hn
  rw [inCore,hw.fderiv_eq,hw.self_of_nhds,Pi.zero_apply,zero_mul,add_zero,fderiv_zero]
  rw [bendLinear_deriv]
  simp only [Pi.zero_apply,flux_zero,deriv_const',zero_div]

set_option maxHeartbeats 1300000 in
-- Use the pointwise differential of the local connection on the chart interior.
theorem rim_core_pass (ε δ : ℝ) :
    K.passes l (K.atRim l ε δ) ∧ K.passes l (K.inCore l ε) := by
  have hi : W l ⊆ (Y₀).chart (I l) := fun _ hy => ((V₀).piece l).inside hy
  have hw := ((V₀).normalized S₀ l).smoothReal
  have hd : ContinuousOn (fderiv ℝ w) (W l) :=
    (hw.continuous_fderiv (by simp)).continuousOn
  have hA : ContinuousOn ((localized hr t ε).curvature.val (I l)) (W l) :=
    ((localized hr t ε).curvature.property.1 (I l)).continuousOn.mono hi
  have hθ : ContinuousOn (fun z => θ ε z) (W l) :=
    fun _ hx => (K.fade_angle_derivative ε l (hi hx)).1.continuousWithinAt
  have hξ : ContinuousOn (fderiv ℝ (K.radialCut δ (I l))) (W l) :=
    fun _ hy => ((K.radial_smooth δ (hi hy)).continuousAt_fderiv (by simp)).continuousWithinAt
  exact ⟨K.passes_weight l (K.passes_linear l hA.neg hθ hξ) hw.continuous.continuousOn,
    K.passes_add l (K.passes_linear l hA.neg hθ hd)
      (K.passes_weight l (K.passes_square l hA) hw.continuous.continuousOn)⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
