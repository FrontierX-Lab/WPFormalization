import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeRim
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleTail

/-! Pass the chart Stokes identity to the actual WP current and shrink the entire tail. -/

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

def coreTerm (ε : ℝ) (x : V) := K.inCore l ε x ((Q₁) (I l) x)

theorem core_term_integrable (ε : ℝ) : Integrable (K.coreTerm l ε) :=
  (K.passes_read l (K.rim_core_pass l ε 0).2 (K.core_off_weight l ε)).2.1

theorem tail_continuous (δ : ℝ) : ContinuousOn (K.radialTail δ (I l)) (W l) := by
  have hi : W l ⊆ (Y₀).chart (I l) := fun _ hy => ((V₀).piece l).inside hy
  have hc : ContinuousOn (K.radialCut δ (I l)) (W l) :=
    fun _ hx => (K.radial_smooth δ (hi hx)).continuousAt.continuousWithinAt
  exact (continuousOn_const.sub hc).congr fun _ hx => Set.indicator_of_mem (hi hx) _

set_option maxHeartbeats 1500000 in
-- The chart calculation now holds without truncating the WP potential.
theorem cap_current (ε δ : ℝ) :
    (∫ y, K.fadeCap ε δ l y) =
      ∫ y, K.radialTail δ (I l) y * K.coreTerm l ε y := by
  obtain ⟨hr',hc⟩ := K.rim_core_pass l ε δ
  have h := K.passes_weight l hc (K.tail_continuous l δ)
  have ht := (K.passes_read l h (fun x hx Q => by
    rw [K.core_off_weight l ε x hx Q,mul_zero])).2.2
  have hu := (K.passes_read l hr' (K.rim_off l ε δ)).2.2
  refine tendsto_nhds_unique hu (ht.congr' (Eventually.of_forall fun j => ?_))
  exact (K.fade_cap_stokes ε δ j l).symm

theorem cap_current_zero (ε : ℝ) :
    Tendsto (fun δ => ∫ y, K.fadeCap ε δ l y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [K.cap_current l ε]
  suffices Tendsto (fun δ => ∫ y, K.radialTail δ (I l) y * K.coreTerm l ε y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : V, (0 : ℝ))) by simpa using this
  have hi := K.core_term_integrable l ε
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.coreTerm l ε y‖)
    (Eventually.of_forall fun δ =>
      (K.radial_tail_meas δ _).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    ?_ hi.norm ?_
  · filter_upwards with δ
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (K.radial_tail_le δ _ y)
  filter_upwards [section_nonzero_ae hr t (I l)] with y hy
  apply tendsto_const_nhds.congr'
  by_cases h : y ∈ (Y₀).chart (I l)
  · have hp := (W₀ t).positive_sq (sectionAt hr t) h (hy h)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with δ he hd
    change 0 < δ at he
    rw [radialTail,Set.indicator_of_mem h,K.radial_above he ((half_lt_self he).trans hd).le,
      sub_self,zero_mul]
  filter_upwards with δ
  rw [radialTail,Set.indicator_of_notMem h,zero_mul]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
