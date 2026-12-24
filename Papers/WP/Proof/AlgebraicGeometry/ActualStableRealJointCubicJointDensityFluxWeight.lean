import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFlux

/-! Integrability and removal of the height cutoff with an additional bounded chart weight. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (G : CrossWeight hr)

local notation "W₂" => heightWeight (hr := hr)

theorem CrossWeight.integrable_mul (l : b₀) {f : V → ℝ} (hf : Integrable f)
    (hz : ∀ y, ((V₀).normalized S₀ l).realWeight y = 0 → f y = 0) :
    Integrable fun y => G.value (i₀ l) y * f y := by
  have hc : ContinuousOn (G.value (i₀ l)) (interior hr (i₀ l)) :=
    fun _ hy => (G.smooth _ _ hy).continuousAt.continuousWithinAt
  have hm : Measurable ((interior hr (i₀ l)).indicator (G.value (i₀ l))) := by
    classical
    exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
  obtain ⟨C,hC⟩ := G.bounded
  refine (hf.norm.const_mul C).mono' ?_ ?_
  · apply (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [Pi.mul_apply, hz y hw, mul_zero]
    simp only [Pi.mul_apply, Set.indicator_of_mem (hy hw)]
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [hz y hw, mul_zero, norm_zero, le_refl]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ y (hy hw)) (norm_nonneg _)

theorem CrossWeight.height_limit (H : Height hr₁) (l : b₀) {f : V → ℝ}
    (hf : Integrable f)
    (hz : ∀ y, ((V₀).normalized S₀ l).realWeight y = 0 → f y = 0) :
    let g := fun y => G.value (i₀ l) y * f y
    Integrable g ∧ (∀ R, Integrable fun y => (W₂) H R (i₀ l) y * g y) ∧
      Tendsto (fun R => ∫ y, (W₂) H R (i₀ l) y * g y) atTop (𝓝 (∫ y, g y)) := by
  intro g
  have hi : Integrable g := G.integrable_mul l hf hz
  have hM (R : ℝ) : AEStronglyMeasurable
      (fun y => (W₂) H R (i₀ l) y * g y) volume := by
    have hc : ContinuousOn ((W₂) H R (i₀ l)) (interior hr (i₀ l)) :=
      fun _ hy => (height_smooth H R hy).continuousAt.continuousWithinAt
    have hv : Measurable ((interior hr (i₀ l)).indicator ((W₂) H R (i₀ l))) := by
      classical
      exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    apply (hv.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [g, Pi.mul_apply, hz y hw, mul_zero]
    simp only [Pi.mul_apply, Set.indicator_of_mem (hy hw)]
  have hb (R : ℝ) : ∀ᵐ y, ‖(W₂) H R (i₀ l) y * g y‖ ≤ ‖g y‖ := by
    filter_upwards with y
    obtain ⟨hp,hq⟩ := height_bound (hr := hr) H R (i₀ l) y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_of_le_one_left (norm_nonneg _) hq
  refine ⟨hi, fun R => hi.norm.mono' (hM R) (hb R), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
    (Eventually.of_forall hM) (Eventually.of_forall hb) hi.norm ?_
  filter_upwards with y
  exact tendsto_const_nhds.congr' ((height_one (hr := hr) H (i₀ l) y).mono
    fun R hR => by simp only [hR, one_mul])

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
