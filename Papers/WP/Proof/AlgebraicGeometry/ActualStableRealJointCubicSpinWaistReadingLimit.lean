import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBandLimit

/-! Pass through the height limit using a common shrinking measurable majorant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

open Set

private theorem waist_shrink {μ b : V → ℝ} (hμ : Measurable μ)
    (hb : Integrable b) :
    Tendsto (fun s : ℝ => ∫ y, (μ ⁻¹' Ioo (s / 2) (3 * s)).indicator b y)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => ∫ y, (μ ⁻¹' Ioo (s / 2) (3 * s)).indicator b y)
      (𝓝[>] 0) (𝓝 (∫ _ : V, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖b y‖)
      (Eventually.of_forall fun _ => (hb.indicator (hμ measurableSet_Ioo)).aestronglyMeasurable)
      ?_ hb.norm ?_
    · filter_upwards with s
      filter_upwards with y
      exact norm_indicator_le_norm_self _ _
    filter_upwards with y
    apply tendsto_const_nhds.congr'
    rcases le_or_gt (μ y) 0 with hy|hy
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (indicator_of_notMem (fun h => hy.not_gt
        ((half_pos (show 0 < s from hs)).trans h.1)) b).symm
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < μ y / 3 by positivity))] with s hs
    change s < μ y / 3 at hs
    exact (indicator_of_notMem (fun h => (show 3 * s < μ y by linarith).not_ge h.2.le) b).symm
  simpa only [integral_zero] using h

theorem waist_reading_limit (H : Height hr₁) (hN : GoodPotential hr₁ K.N)
    (hb : K.HeightBound H) (ε : ℝ)
    (h : ∀ l : b₀, ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y) :
    Tendsto (K.bandReading H ε) (𝓝[>] 0) (𝓝 0) := by
  choose δ b hδ hi hp hbound using h
  let U := fun (s : ℝ) (l : b₀) => K.moment (i₀ l) ⁻¹' Ioo (s / 2) (3 * s)
  let F := fun (s : ℝ) (l : b₀) => (U s l).indicator (b l)
  have hfi (s : ℝ) (l : b₀) : Integrable (F s l) :=
    (hi l).indicator ((K.moment_measurable _) measurableSet_Ioo)
  have hsum : Tendsto (fun s => ∑ l, ∫ y, F s l y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ fun l _ =>
      waist_shrink (K.moment_measurable (i₀ l)) (hi l)
    simpa only [Finset.sum_const_zero] using ht
  have hδ' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, s < δ l :=
    eventually_all.mpr fun l => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hδ l))
  refine squeeze_zero_norm' ?_ hsum
  have ha : 0 < a / 4 / 2 := by have := K.positive; positivity
  filter_upwards [self_mem_nhdsWithin,hδ',eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ha)] with s hs hsδ hs'
  change 0 < s at hs
  change s < a / 4 / 2 at hs'
  obtain ⟨hiR,hl⟩ := K.band_height_limit H hN hb ε hs (by linarith)
  rw [bandReading,hl.limUnder_eq]
  apply le_of_tendsto hl.norm
  filter_upwards [hiR] with R hR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hR l).norm (hfi s l) ?_)
  filter_upwards [small_full hr l] with y hy
  change ‖(W₂) H R (i₀ l) y * K.bandDefect ε s l y‖ ≤ (U s l).indicator (b l) y
  by_cases hmem : y ∈ U s l
  · rw [indicator_of_mem hmem]
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · rw [K.spin_decomposition ε s l y 0]
      change ‖_ * (((V₀).normalized S₀ l).realWeight y * _)‖ ≤ _
      rw [hw,zero_mul,mul_zero,norm_zero]
      exact hp l y
    obtain ⟨hu,hv⟩ := height_bound (hr := hr) H R (i₀ l) y
    rw [norm_mul,Real.norm_of_nonneg hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (hbound l y (hy hw) s hs (hsδ l))
  rw [indicator_of_notMem hmem,K.band_defect_off ε hs l y hmem,mul_zero,norm_zero]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
