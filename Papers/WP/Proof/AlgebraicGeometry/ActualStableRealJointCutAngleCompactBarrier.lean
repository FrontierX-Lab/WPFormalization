import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRadialSupport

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



theorem compact_integrable {ε δ : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε) (l : b₀) :
    Integrable (K.compactFlux ε δ l) :=
  ((K.radial_product ε δ l).sub ((K.one_factor_sum ε δ).1 l)).congr
    (K.compact_flux_ae hd he l).symm

theorem compact_barrier {ε δ : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε) (l : b₀) :
    (∀ j, Integrable fun y => K.barrier j (i₀ l) y * K.compactFlux ε δ l y) ∧
      Tendsto (fun j => ∫ y, K.barrier j (i₀ l) y * K.compactFlux ε δ l y)
        atTop (𝓝 (∫ y, K.compactFlux ε δ l y)) := by
  have hi := K.compact_integrable hd he l
  have hr' (j : ℕ) (y : V) (hy : y ∈ interior hr (i₀ l)) :
      ContDiffAt ℝ 1 (K.barrier j (i₀ l)) y ∧ ‖K.barrier j (i₀ l) y‖ ≤ 1 :=
    K.shield_regular (shieldSize_bounds j).1
      (le_trans (shieldSize_bounds j).2 (by norm_num)) _ hy
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun y => K.barrier j (i₀ l) y * K.compactFlux ε δ l y) volume := by
    have hc : ContinuousOn (K.barrier j (i₀ l)) (interior hr (i₀ l)) :=
      fun y hy => (hr' j y hy).1.continuousAt.continuousWithinAt
    have hv : Measurable ((interior hr (i₀ l)).indicator (K.barrier j (i₀ l))) := by
      classical
      exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    apply (hv.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [Pi.mul_apply,compactFlux,hw,zero_mul,mul_zero]
    simp only [Pi.mul_apply,Set.indicator_of_mem (hy hw)]
  have hb (j : ℕ) : ∀ᵐ y, ‖K.barrier j (i₀ l) y * K.compactFlux ε δ l y‖ ≤
      ‖K.compactFlux ε δ l y‖ := by
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [compactFlux,hw,zero_mul,mul_zero,le_refl]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr' j y (hy hw)).2
  refine ⟨fun j => hi.norm.mono' (hm j) (hb j),?_⟩
  refine tendsto_integral_of_dominated_convergence _ hm hi.norm hb ?_
  filter_upwards with y
  simpa only [one_mul,barrier] using
    (K.shield_limit shieldSize_limit (fun k => (shieldSize_bounds k).1) (i₀ l) y).mul_const
      (K.compactFlux ε δ l y)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
