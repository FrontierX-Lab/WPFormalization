import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeCutoff

/-! Remove a common local height cutoff against an integrable chart density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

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
local notation "W₂" => heightWeight (hr := hr)

variable {hr}

theorem exchange_mask_limit (F : J₀ → V → ℝ)
    (hi : ∀ l, Integrable fun y => ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y)
    (χ : ℝ → J₀ → V → ℝ)
    (hc : ∀ R : ℝ, 0 < R → ∀ i, ∀ x ∈ interior hr i, ContinuousAt (χ R i) x)
    (hb : ∀ R i, ∀ x ∈ interior hr i, χ R i x ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i, ∀ x ∈ interior hr i, ∀ᶠ R in atTop, χ R i x = 1) :
    Tendsto (fun R => ∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y *
      (χ R * F) (i₀ l) y) atTop
      (𝓝 (∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y)) := by
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  let f (y : V) := ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y
  have hf : Integrable f := hi l
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hm : ContinuousOn (χ R (i₀ l)) (interior hr (i₀ l)) :=
      fun _ hy => (hc R hR _ _ hy).continuousWithinAt
    have hχ : Measurable ((interior hr (i₀ l)).indicator (χ R (i₀ l))) := by
      classical
      exact hm.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    apply (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [Pi.mul_apply, f, hw, zero_mul, mul_zero]
    simp only [Pi.mul_apply, f, Set.indicator_of_mem (hy hw)]
    exact mul_left_comm _ _ _
  · filter_upwards with R
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [f, hw, zero_mul, le_refl]
    obtain ⟨hp,hq⟩ := hb R _ _ (hy hw)
    rw [Pi.mul_apply, Pi.mul_apply, mul_left_comm, norm_mul, Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_left (norm_nonneg _) hq
  filter_upwards [small_full hr l] with y hy
  apply tendsto_const_nhds.congr'
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · filter_upwards with R
    rw [hw,zero_mul,zero_mul]
  filter_upwards [he _ _ (hy hw)] with R hR
  rw [Pi.mul_apply,Pi.mul_apply,hR,one_mul]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
