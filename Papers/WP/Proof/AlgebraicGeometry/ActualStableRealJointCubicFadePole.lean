import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCore
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePoleError

/-! The compact angle can be replaced by its pure chart pole along every positive scale. -/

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

theorem fade_cap_mask {ε δ : ℝ} (l : C) (hi : Integrable (K.fadeCap ε δ l)) :
    (∀ j, Integrable fun y => K.barrier j (i₀ l) y * K.fadeCap ε δ l y) ∧
      Tendsto (fun j => ∫ y, K.barrier j (i₀ l) y * K.fadeCap ε δ l y)
        atTop (𝓝 (∫ y, K.fadeCap ε δ l y)) := by
  have hr' (j : ℕ) (y : V) (hy : y ∈ interior hr (i₀ l)) :
      ContDiffAt ℝ 1 (K.barrier j (i₀ l)) y ∧ ‖K.barrier j (i₀ l) y‖ ≤ 1 :=
    K.shield_regular (shieldSize_bounds j).1
      (le_trans (shieldSize_bounds j).2 (by norm_num)) _ hy
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun y => K.barrier j (i₀ l) y * K.fadeCap ε δ l y) volume := by
    have hc : ContinuousOn (K.barrier j (i₀ l)) (interior hr (i₀ l)) :=
      fun y hy => (hr' j y hy).1.continuousAt.continuousWithinAt
    have hv : Measurable ((interior hr (i₀ l)).indicator (K.barrier j (i₀ l))) := by
      classical
      exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    apply (hv.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [Pi.mul_apply,fadeCap,fadeCapAt,hw,zero_mul,mul_zero]
    simp only [Pi.mul_apply,Set.indicator_of_mem (hy hw)]
  have hb (j : ℕ) : ∀ᵐ y, ‖K.barrier j (i₀ l) y * K.fadeCap ε δ l y‖ ≤
      ‖K.fadeCap ε δ l y‖ := by
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [fadeCap,fadeCapAt,hw,zero_mul,mul_zero,le_refl]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr' j y (hy hw)).2
  refine ⟨fun j => hi.norm.mono' (hm j) (hb j),?_⟩
  refine tendsto_integral_of_dominated_convergence _ hm hi.norm hb ?_
  filter_upwards with y
  simpa only [one_mul,barrier] using
    (K.shield_limit shieldSize_limit (fun k => (shieldSize_bounds k).1) (i₀ l) y).mul_const
      (K.fadeCap ε δ l y)


def regularSum (ε δ : ℝ) := ∑ l, ∫ y, K.fadeCap ε δ l y

theorem regular_masked (ε δ : ℝ) : K.masked (K.fadeCap ε δ) (K.regularSum ε δ) := by
  have h (l : C) := K.fade_cap_mask l (K.fade_cap_integrable ε δ l)
  exact ⟨Eventually.of_forall fun j l => (h l).1 j,
    tendsto_finsetSum Finset.univ fun l _ => (h l).2⟩

theorem regular_vanish (ε : ℝ) :
    Tendsto (K.regularSum ε) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun l _ => K.cap_current_zero l ε)
  rw [Finset.sum_const_zero] at ht
  exact ht

def barePole (ε δ : ℝ) (l : C) (x : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight x *
    bendLinear ((Q₁) i x) (a⁻¹ • K.chartPole i x) (fderiv ℝ (K.radialCut δ i) x)
      (-(localized hr t ε).curvature.val i x)

theorem bare_pole_sub (ε δ : ℝ) (l : C) (x : V) :
    K.capSquareRing ε δ l x = K.barePole ε δ l x - K.fadeCap ε δ l x := by
  let i := i₀ l
  have e : collisionAngular hr t ε i x =
      a⁻¹ • K.chartPole i x - a⁻¹ • K.chartCorrection ε i x := by
    rw [← smul_sub,← K.pole_decomposition ε i x]
    exact (inv_smul_smul₀ K.positive.ne' _).symm
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  unfold capSquareRing barePole fadeCap fadeCapAt
  dsimp only
  rw [e,← mul_sub]
  congr 1
  simp_rw [← bendCoeff_one,← probe_flux K.positive _ _ _ _ hd]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf (Q A : Alt d₀ 2) (η θ : Alt d₀ 1) (ζ : V →L[ℝ] ℝ) :
      Weak.flux Q A (η - θ) ζ = Weak.flux Q A η ζ - Weak.flux Q A θ ζ := by
    simpa only [one_mul,one_smul] using flux_sub Q A η θ ζ 1
  rw [smul_sub,hf,mul_sub]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
