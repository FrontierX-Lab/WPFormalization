import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentBalance

/-! Remove the height cutoff from the compact coefficient by dominated convergence. -/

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

theorem height_cap_volume_limit (H : Height hr₁) (k : ℕ) (ε : ℝ) {u : ℝ → ℝ}
    (hu : Continuous u) {C : ℝ} (hm : ∀ z, ‖u z‖ ≤ C) (l : b₀) :
    let f := fun y => u (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y
    Integrable f ∧ (∀ R, Integrable fun y => (W₂) H R (i₀ l) y * f y) ∧
      Tendsto (fun R => ∫ y, (W₂) H R (i₀ l) y * f y) atTop (𝓝 (∫ y, f y)) := by
  intro f
  have hi := K.height_cap_coeff_integrable k ε l
  have hf : Integrable f := by
    refine (hi.norm.const_mul C).mono'
      ((hu.measurable.comp (K.moment_measurable _)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) ?_
    filter_upwards with y
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  have hM (R : ℝ) : AEStronglyMeasurable
      (fun y => (W₂) H R (i₀ l) y * f y) volume := by
    have hc : ContinuousOn ((W₂) H R (i₀ l)) (interior hr (i₀ l)) :=
      fun _ hy => (height_smooth H R hy).continuousAt.continuousWithinAt
    have hv : Measurable ((interior hr (i₀ l)).indicator ((W₂) H R (i₀ l))) := by
      classical
      exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    apply (hv.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
    filter_upwards [small_full hr l] with y hy
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [f, Pi.mul_apply, heightCapCoeff, hw, zero_mul, mul_zero]
    simp only [Pi.mul_apply, Set.indicator_of_mem (hy hw)]
  have hb (R : ℝ) : ∀ᵐ y, ‖(W₂) H R (i₀ l) y * f y‖ ≤ ‖f y‖ := by
    filter_upwards with y
    obtain ⟨hp,hq⟩ := height_bound (hr := hr) H R (i₀ l) y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_of_le_one_left (norm_nonneg _) hq
  refine ⟨hf, fun R => hf.norm.mono' (hM R) (hb R), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall hM) (Eventually.of_forall hb) hf.norm ?_
  filter_upwards with y
  exact tendsto_const_nhds.congr' ((height_one (hr := hr) H (i₀ l) y).mono
    fun R hR => by simp only [hR, one_mul])

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
