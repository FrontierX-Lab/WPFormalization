import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCombine

/-! Polarize the truncated smooth measurements with normal and tangential derivatives. -/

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

theorem passes_flux {A : V → Alt d₀ 2} {η : V → Alt d₀ 1} {ξ : V → V →L[ℝ] ℝ}
    (ha : ContinuousOn A (W l)) (he : ContinuousOn η (W l)) (hx : ContinuousOn ξ (W l)) :
    K.passes l (fun x Q => flux Q (A x) (η x) (ξ x)) := by
  have hw : ContinuousOn (fun y => realModelOneWedge (ξ y) (η y)) (W l) := by
    let R := ContinuousLinearMap.smulRightL ℝ V (Alt d₀ 1)
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ
    exact L.continuous.comp_continuousOn ((R.continuous.comp_continuousOn hx).clm_apply he)
  simp_rw [← localized_flux,localizedMass,add_assoc]
  refine K.passes_sum l _ fun i => K.passes_sum l _ fun j => ?_
  exact K.passes_weight l (K.passes_volume l ((ha.const_smul (node i)).add
    (hw.const_smul (node j)))) continuousOn_const

set_option maxHeartbeats 1200000 in
-- Identify the coefficient of the same family of real scalar perturbations.
theorem passes_linear {A : V → Alt d₀ 2} {η : V → Alt d₀ 1} {ξ : V → V →L[ℝ] ℝ}
    (ha : ContinuousOn A (W l)) (he : ContinuousOn η (W l)) (hx : ContinuousOn ξ (W l)) :
    K.passes l (fun x Q => bendLinear Q (η x) (ξ x) (A x)) := by
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  simp_rw [← bendCoeff_one, ← probe_flux K.positive _ _ _ _ hd]
  refine K.passes_sum l _ fun i => ?_
  exact K.passes_weight l
    (K.passes_flux l (ha.const_smul (positiveNode a i)) (he.const_smul (positiveNode a i)) hx)
    continuousOn_const

theorem passes_square {A : V → Alt d₀ 2} (ha : ContinuousOn A (W l)) :
    K.passes l (fun x Q => capSquare Q (A x)) := by
  have hz : K.passes l (fun _ Q => liouville Q) := by
    simpa only [add_zero] using
      K.passes_volume l (A := fun _ => 0) continuousOn_const
  simp_rw [← probe_cap_square K.positive]
  refine K.passes_sum l _ fun i => K.passes_weight l ?_ continuousOn_const
  have hh := K.passes_volume l (ha.const_smul (positiveNode a i)).neg
  simpa only [Pi.neg_apply,Pi.smul_apply,neg_one_mul,sub_eq_add_neg] using
    K.passes_add l hz (K.passes_weight l hh (u := fun _ => -1) continuousOn_const)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
