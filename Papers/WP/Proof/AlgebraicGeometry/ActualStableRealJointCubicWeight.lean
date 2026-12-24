import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicPole
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicRate

/-! A uniform bound on the radial wedge of the physical moment and the chart pole. -/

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

open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)

local notation "D₀" => fun i y => Real.log (Collision.Weight.value (W₀ t) i y)

theorem core_log (l : b₀) :
    ∃ B : ℝ, ∀ y ∈ K.compactCore l, ‖fderiv ℝ ((D₀) (i₀ l)) y‖ ≤ B := by
  refine (K.core_compact l).exists_bound_of_continuousOn ?_
  intro y hy
  have h := ((V₀).piece l).inside hy.1
  have hw := ((W₀ t).smooth (i₀ l)).contDiffAt (((Y₀).chartOpen _).mem_nhds h)
  exact ((hw.log ((W₀ t).positive _ _ h).ne').fderiv_right
    (show ∞ + 1 ≤ ∞ by simp)).continuousAt.continuousWithinAt

local notation "T₀₀" i:max x:max => spinEnergy K.N i (K.coreRadius i) x

set_option maxHeartbeats 800000 in
-- The real chart, collision coordinate and rotated energy share dependent indices.
theorem weighted_pole (hN : GoodPotential hr₁ K.N)
    (hx : x ∈ interior hr i) (hu : K.coreRadius i x ≤ 1) {B C : ℝ}
    (hb : ‖fderiv ℝ ((D₀) i) x‖ ≤ B)
    (hc : K.moment i x * Annuli.scale (K.coreRadius i x) ≤ C) (u : V) :
    ‖(K.moment i x • K.chartPole i x) ![u]‖ ^ 2 ≤
      ((‖a‖ * ‖realChernCoefficient‖) ^ 2 * (B ^ 2 + C ^ 2)) * (T₀₀ i x) u := by
  have ha := (forget hr).analytic_density i t (c₁ x) hx.1
  have hw := ((W₀ t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  have hz := section_smooth_ne hr i hx.1 t hx.2.2
  have ht := energy_control hx.2 (hN.1 i x hx.2) (K.coreRadius i)
  have hm : K.moment i x ∈ Set.Icc (0 : ℝ) 1 :=
    pairMoment_bounds 0 t.succ (K.projection i x)
  have hd := damped_pole ha hz hw ((W₀ t).positive i x hx.1)
    (K.core_germ hx.1) hu u (T := (T₀₀ i x) u) hm hc hb
    ((ht.1 u).trans (le_max_left _ _)) ((ht.2.1 u).trans (le_max_left _ _))
    ((ht.1 _).trans (le_max_right _ _)) ((ht.2.1 _).trans (le_max_right _ _))
  rw [ContinuousAlternatingMap.smul_apply,norm_smul,Real.norm_of_nonneg hm.1]
  refine (pow_le_pow_left₀ (mul_nonneg hm.1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (K.chart_pole_bound hx u) hm.1) 2).trans ?_
  rw [mul_left_comm (K.moment i x),mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
