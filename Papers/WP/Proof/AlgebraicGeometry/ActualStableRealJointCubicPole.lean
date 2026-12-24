import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleChartPole
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCoreSpin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogDampedPole

/-! A moment times the collision pole is controlled by the two rotated energies. -/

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

private theorem inverse_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) {p : E} (hd : DifferentiableAt ℝ f p) (hz : f p ≠ 0) (u : E) :
    complexLineGaugeForm (fun y => (f y)⁻¹) p ![u] =
      -((f p)⁻¹ * fderiv ℝ f p u) := by
  have he : (fun y => (f y)⁻¹ * f y) =ᶠ[𝓝 p] (fun _ => (1 : ℂ)) :=
    (hd.continuousAt.eventually_ne hz).mono fun _ hy => inv_mul_cancel₀ hy
  have h := complexLineGaugeForm_mul (fun y => (f y)⁻¹) f (hd.inv hz) hd (inv_ne_zero hz) hz
  have h₀ : complexLineGaugeForm (fun y => (f y)⁻¹ * f y) p = 0 := by
    unfold complexLineGaugeForm
    rw [he.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) p).fderiv,
      smul_zero]
    rfl
  rw [h₀] at h
  have hv := eq_neg_of_add_eq_zero_left h.symm
  rw [hv, ContinuousAlternatingMap.neg_apply]
  rfl

theorem chart_pole_bound (hx : x ∈ interior hr i) (u : V) :
    ‖K.chartPole i x ![u]‖ ≤ ‖a‖ * ‖realChernCoefficient‖ *
      ‖((forget hr).density i t (c₁ x))⁻¹ *
        fderiv ℝ ((forget hr).density i t ∘ c₁) x u‖ := by
  let f := (forget hr).density i t ∘ c₁
  have h : DifferentiableAt ℝ f x :=
    (((forget hr).analytic_density i t (c₁ x) hx.1).restrictScalars (𝕜 := ℝ)).differentiableAt.comp
      x (c₁).differentiableAt
  have hz : f x ≠ 0 := section_nonzero hr t i hx.1 hx.2.2
  change ‖a * realChernCoefficient
    (complexLineGaugeForm (fun y => (f y)⁻¹) x ![u])‖ ≤ _
  rw [inverse_value _ h hz, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((realChernCoefficient.le_opNorm _).trans ?_) (norm_nonneg _)
  rw [norm_neg]
  exact le_rfl

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
