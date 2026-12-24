import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSide

/-! Removing the height cutoff at every interpolation node of the fixed background. -/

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


open SmoothCurves Physical.Weak.Annuli

variable (E : FixedClosed hr) (H : Height (stable_succ hr))

theorem fixed_side_meas (R z b ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (l : b₀) :
    AEStronglyMeasurable (K.fixedSide E H R z b ε u l) volume := by
  let i := i₀ l
  let G := fun y => flux (K.fixedBackground E z i y)
    (b • (-(localized hr t ε).curvature.val i y)) (b • collisionAngular hr t ε i y)
    (fderiv ℝ (heightWeight (hr := hr) H R i) y)
  have hc : ContinuousOn G (interior hr i) := by
    intro y hy
    have hq := K.fixed_background_closed E z i y hy
    have hp := residue_weak hr t (-b) ε i hy.1 hy.2
    rw [neg_neg, neg_smul] at hp
    have hξ := (height_smooth H R hy).continuousAt_fderiv (by simp)
    simp only [G, smul_neg]
    exact (continuous_flux_at hq.1 hp.2.1 hp.1 hξ).continuousWithinAt
  have hm : Measurable ((interior hr i).indicator G) := by
    classical
    exact hc.measurable_piecewise continuousOn_const (interior_open hr _).measurableSet
  have hw := ((V₀).normalized S₀ l).smoothReal.continuous.measurable
  apply (hw.mul ((hu.measurable.comp (K.moment_measurable i)).mul hm)).aestronglyMeasurable.congr
  filter_upwards [small_full hr l] with y hy
  by_cases h : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [fixedSide, Pi.mul_apply, h, zero_mul]
  have he : y ∈ interior hr i := hy h
  simp only [Pi.mul_apply, Set.indicator_of_mem he]
  rfl

theorem fixed_side_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (z b ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) :
    (∀ᶠ R in atTop, ∀ l, Integrable (K.fixedSide E H R z b ε u l)) ∧
      Tendsto (fun R => ∑ l, ∫ y, K.fixedSide E H R z b ε u l y) atTop (𝓝 0) := by
  have hh (l : b₀) : (∀ᶠ R in atTop, Integrable (K.fixedSide E H R z b ε u l)) ∧
      Tendsto (fun R => ∫ y, K.fixedSide E H R z b ε u l y) atTop (𝓝 0) := by
    obtain ⟨B, hi, hB⟩ := K.fixed_side_bound E H hE hN hb z b ε hs hz hm l
    have hM := fun R => K.fixed_side_meas E H R z b ε hu l
    refine ⟨hB.mono fun R hR => hi.mono' (hM R) hR, ?_⟩
    rw [← show (∫ _ : V, (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hM) hB hi ?_
    filter_upwards [small_full hr l] with y hy
    apply tendsto_const_nhds.congr'
    by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
    · filter_upwards with R
      rw [fixedSide, hw, zero_mul]
    filter_upwards [height_stationary H (hy hw)] with R hR
    rw [fixedSide, hR, flux_zero, mul_zero, mul_zero]
  refine ⟨eventually_all.mpr fun l => (hh l).1, ?_⟩
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun l _ => (hh l).2

theorem fixed_edge_expand (R z ε : ℝ) (u : ℝ → ℝ) {k : ℕ} (hk : k < d₀) (l : b₀) :
    K.fixedEdge E H R z k ε u l = fun y => ∑ j : Fin d₀,
      probeWeight a k j * K.fixedSide E H R z (positiveNode a j) ε u l y := by
  funext y
  rw [fixedEdge, ← probe_flux K.positive _ _ _ _ hk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fixedSide]
  ring

theorem fixed_edge_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (z ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) {k : ℕ} (hk : k < d₀) :
    (∀ᶠ R in atTop, ∀ l, Integrable (K.fixedEdge E H R z k ε u l)) ∧
      Tendsto (fun R => ∑ l, ∫ y, K.fixedEdge E H R z k ε u l y) atTop (𝓝 0) := by
  have h := fun j : Fin d₀ =>
    K.fixed_side_limit E H hE hN hb z (positiveNode a j) ε hu hs hz hm
  have hi := eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => ((h j).2).const_mul (probeWeight a k j)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  simp_rw [K.fixed_edge_expand E H _ z ε u hk]
  refine ⟨hi.mono fun R hR => (finite_average (probeWeight a k)
    (fun j => K.fixedSide E H R z (positiveNode a j) ε u) hR).1, ht.congr' ?_⟩
  filter_upwards [hi] with R hR
  exact (finite_average (probeWeight a k)
    (fun j => K.fixedSide E H R z (positiveNode a j) ε u) hR).2.symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
