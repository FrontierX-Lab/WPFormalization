import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeOrbitTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitUniform

/-! Bound the leading angular remainder by an actual orbit velocity with smooth coefficient. -/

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


variable (S : K.PatchList)
variable {i : Index (families (stable_succ hr))}
variable {x τ : RealModel (WP.dimension g (n + 1))}

set_option maxHeartbeats 1400000 in
-- A large leading angular remainder must occur on an actual moving sheet at the same moment.
theorem orbit_witness (hx : x ∈ K.collar S i) (hn : liouville ((Q₁) i x) ≠ 0)
    (ht : ∀ z, ((Q₁) i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (ε : ℝ) {b : ℝ} (hb : b < |K.unitRemainder S ε i x τ|) :
    ∃ l, ∃ p ∈ S l, ∃ y ∈ interior hr (i₀ l), p.weight y ≠ 0 ∧
      K.moment (i₀ l) y = K.moment i x ∧
      b < ‖K.orbitConnection ε (i₀ l) y‖ * ‖deriv (p.orbit y) 0‖ := by
  have hp : 0 < K.weightTotal S i x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun p _ => K.trace_nonneg p i x) hx.2.2.symm
  by_contra! h
  apply (mul_lt_mul_of_pos_left hb hp).not_ge
  rw [← abs_of_pos hp, ← abs_mul, K.unit_remainder S hx.2, abs_of_pos hp]
  unfold weightTotal
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hpl => ?_)
  obtain ⟨J,hJ,y,hy,hw,he⟩ := K.orbit_trace p hx.1 hn ht ε (K.globalShift S i x)
  rw [he,hw,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (p.bounds _).1]
  by_cases hj : p.weight (y j) = 0
  · simp [hj]
  refine mul_le_mul_of_nonneg_left ?_ (p.bounds _).1
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (h l p hpl _ (hy j).2.1 hj (hy j).2.2)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
