import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedFirstLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeSideLimit

/-! A bounded interior test leaves no contribution from the derivative of the height cutoff. -/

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


variable (E : FixedClosed hr) (G : CrossWeight hr) (H : Height (stable_succ hr))

theorem fixed_weight_side_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (z b ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => G.value (i₀ l) y * K.fixedSide E H R z b ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, G.value (i₀ l) y * K.fixedSide E H R z b ε u l y)
      atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := G.bounded
  let F (R : ℝ) (l : b₀) (y : V) := G.value (i₀ l) y * K.fixedSide E H R z b ε u l y
  have hh (l : b₀) : (∀ᶠ R in atTop, Integrable (F R l)) ∧
      Tendsto (fun R => ∫ y, F R l y) atTop (𝓝 0) := by
    obtain ⟨B,hi,hB⟩ := K.fixed_side_bound E H hE hN hb z b ε hs hz hm l
    let i := i₀ l
    have hc : ContinuousOn (G.value i) (interior hr i) :=
      fun y hy => (G.smooth i y hy).continuousAt.continuousWithinAt
    have hmeas : Measurable ((interior hr i).indicator (G.value i)) := by
      classical
      exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
    have hM (R : ℝ) : AEStronglyMeasurable (F R l) volume := by
      apply (hmeas.aestronglyMeasurable.mul (K.fixed_side_meas E H R z b ε hu l)).congr
      filter_upwards [small_full hr l] with y hy
      by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
      · simp only [Pi.mul_apply,F,fixedSide,hw,zero_mul,mul_zero]
      simp only [Pi.mul_apply,F,Set.indicator_of_mem (hy hw),i]
    have hb' : ∀ᶠ R in atTop, ∀ᵐ y, ‖F R l y‖ ≤ |D| * B y := by
      filter_upwards [hB] with R hR
      filter_upwards [hR,small_full hr l] with y hy ht
      have hp := (norm_nonneg _).trans hy
      by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
      · simp only [F,fixedSide,hw,zero_mul,mul_zero,norm_zero]
        exact mul_nonneg (abs_nonneg _) hp
      simp only [F,norm_mul]
      exact mul_le_mul ((hD i y (ht hw)).trans (le_abs_self _)) hy
        (norm_nonneg _) (abs_nonneg _)
    refine ⟨hb'.mono fun R hR => (hi.const_mul |D|).mono' (hM R) hR,?_⟩
    rw [← show (∫ _ : V, (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => |D| * B y)
      (Eventually.of_forall hM) hb' (hi.const_mul |D|) ?_
    filter_upwards [small_full hr l] with y hy
    apply tendsto_const_nhds.congr'
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · filter_upwards with R
      simp only [F,fixedSide,hw,zero_mul,mul_zero]
    filter_upwards [height_stationary H (hy hw)] with R hR
    simp only [F,fixedSide,hR,flux_zero,mul_zero]
  refine ⟨eventually_all.mpr fun l => (hh l).1,?_⟩
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun l _ => (hh l).2

theorem fixed_weight_edge_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (z ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) {k : ℕ} (hk : k < d₀) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      G.value (i₀ l) y * K.fixedEdge E H R z k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, G.value (i₀ l) y * K.fixedEdge E H R z k ε u l y)
      atTop (𝓝 0) := by
  let F (R : ℝ) (j : Fin d₀) (l : b₀) (y : V) :=
    G.value (i₀ l) y * K.fixedSide E H R z (positiveNode a j) ε u l y
  have h := fun j : Fin d₀ =>
    K.fixed_weight_side_limit E G H hE hN hb z (positiveNode a j) ε hu hs hz hm
  have hi := eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => ((h j).2).const_mul (probeWeight a k j)
  simp only [mul_zero,Finset.sum_const_zero] at ht
  have he (R : ℝ) (l : b₀) (y : V) :
      G.value (i₀ l) y * K.fixedEdge E H R z k ε u l y =
        ∑ j, probeWeight a k j * F R j l y := by
    rw [K.fixed_edge_expand E H R z ε u hk,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨hi.mono fun R hR => (finite_average (probeWeight a k) (F R) hR).1,ht.congr' ?_⟩
  exact hi.mono fun R hR => (finite_average (probeWeight a k) (F R) hR).2.symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
