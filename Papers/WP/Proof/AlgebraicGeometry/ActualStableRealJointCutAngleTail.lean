import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleMultiple

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


def radialTail (δ : ℝ) (i : J₀) : V → ℝ :=
  ((Y₀).chart i).indicator (fun y => 1 - K.radialCut δ i y)

theorem radial_tail_meas (δ : ℝ) (i : J₀) : Measurable (K.radialTail δ i) := by
  classical
  have h : ContinuousOn (fun y => 1 - K.radialCut δ i y) ((Y₀).chart i) :=
    continuousOn_const.sub fun _ hx => (K.radial_smooth δ hx).continuousAt.continuousWithinAt
  exact h.measurable_piecewise continuousOn_const ((Y₀).chartOpen i).measurableSet

theorem radial_tail_le (δ : ℝ) (i : J₀) (y : V) : ‖K.radialTail δ i y‖ ≤ 1 := by
  by_cases h : y ∈ (Y₀).chart i
  · rw [radialTail,Set.indicator_of_mem h,Real.norm_eq_abs]
    have hh : K.radialCut δ i y ≤ 1 := Real.smoothTransition.le_one _
    have hh' : 0 ≤ K.radialCut δ i y := Real.smoothTransition.nonneg _
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [radialTail,Set.indicator_of_notMem h,norm_zero]
  exact zero_le_one

theorem radial_tail_limit (ε : ℝ) (l : b₀) :
    Tendsto (fun δ => ∫ y, K.radialTail δ (i₀ l) y * K.oneFactor ε ε l y)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  suffices Tendsto (fun δ => ∫ y, K.radialTail δ (i₀ l) y * K.oneFactor ε ε l y) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : V, (0 : ℝ))) by simpa using this
  have hi := (K.one_factor_sum ε ε).1 l
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.oneFactor ε ε l y‖)
    (Eventually.of_forall fun δ =>
      (K.radial_tail_meas δ _).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    ?_ hi.norm ?_
  · filter_upwards with δ
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (K.radial_tail_le δ _ y)
  filter_upwards [section_nonzero_ae hr t (i₀ l)] with y hy
  apply tendsto_const_nhds.congr'
  by_cases h : y ∈ (Y₀).chart (i₀ l)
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
