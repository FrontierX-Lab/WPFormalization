import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassConformal
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Local metric speed in an actual filled chart. The curve only needs
to be defined and differentiable near the time under consideration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology ContDiff

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- In an actual chart, the local chord bound and the continuous positive
coefficient control the right metric derivative. -/
private theorem right_chart_speed_of_chord_bound
    {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] (p : M) (w : ℂ → ℝ)
    (hPos : ∀ z ∈ (chartAt ℂ p).target, 0 < w z)
    (hCont : ∀ z ∈ (chartAt ℂ p).target, ContinuousAt w z)
    (hChord : ∀ u v : ℂ, ∀ R K : ℝ, closedBall u R ⊆ (chartAt ℂ p).target →
      (∀ z ∈ closedBall u R, w z ≤ K) → v ∈ closedBall u R →
      ENNReal.ofReal (dist ((chartAt ℂ p).symm u) ((chartAt ℂ p).symm v)) ≤
        ENNReal.ofReal (Real.sqrt K * ‖v-u‖))
    (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source)
    (hγ : ContinuousAt γ t) (hDiff : DifferentiableAt ℝ ((chartAt ℂ p) ∘ γ) t) :
    ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      dist (γ s) (γ t) ≤
        (Real.sqrt (w (chartAt ℂ p (γ t))) * ‖deriv ((chartAt ℂ p) ∘ γ) t‖ + ε) * (s-t) := by
  intro ε hε
  let H := (chartAt ℂ p) ∘ γ
  let u := H t
  let L := Real.sqrt (w u)
  let v := ‖deriv H t‖
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  let δ := min 1 (ε / (L + v + 1))
  have hDen : 0 < L + v + 1 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hDen)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hErr : (L + δ) * (v + δ) ≤ L * v + ε := by
    have hA := mul_le_mul_of_nonneg_left (show L + v + δ ≤ L + v + 1 by linarith) hδ.le
    have hB : δ * (L + v + 1) ≤ ε :=
      (le_div_iff₀ hDen).mp (min_le_right 1 _)
    linarith
  have hu : u ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source ht
  have hW := hCont u hu
  have hSmall : ∀ᶠ z in 𝓝 u, Real.sqrt (w z) < L + δ :=
    (Real.continuous_sqrt.continuousAt.comp hW).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  have hTarget : ∀ᶠ w in 𝓝 u, w ∈ (chartAt ℂ p).target :=
    (chartAt ℂ p).open_target.mem_nhds hu
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hTarget.and hSmall)
  have hBall' (z : ℂ) (hw : ‖z-u‖ ≤ r/2) :
      z ∈ (chartAt ℂ p).target ∧ w z ≤ (L + δ)^2 := by
    have hw' : z ∈ ball u r := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    obtain ⟨hT,hCoeff⟩ := hBall hw'
    refine ⟨hT, ?_⟩
    rw [← Real.sq_sqrt (hPos z hT).le]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hL hδ.le)).mpr hCoeff.le
  have hHere : ∀ᶠ s in 𝓝[>] t, γ s ∈ (chartAt ℂ p).source :=
    nhdsWithin_le_nhds (hγ.eventually ((chartAt ℂ p).open_source.mem_nhds ht))
  have hClose : ∀ᶠ s in 𝓝[>] t, ‖H s-u‖ < r/2 := by
    have hh := hDiff.continuousAt.eventually
      (Metric.ball_mem_nhds u (half_pos hr))
    exact nhdsWithin_le_nhds (hh.mono (fun s hs => by
      change dist (H s) u < r/2 at hs
      rwa [dist_eq_norm] at hs))
  have hFil : 𝓝[>] t ≤ 𝓝[≠] t :=
    nhdsWithin_mono t (fun _ (hs : _ ∈ Ioi t) => by
      simpa only [mem_compl_iff,mem_singleton_iff] using hs.ne')
  have hSlope : ∀ᶠ s in 𝓝[>] t, ‖slope H t s‖ < v + δ :=
    (hDiff.hasDerivAt.tendsto_slope.mono_left hFil).norm.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  filter_upwards [hHere,hClose,hSlope,eventually_mem_nhdsWithin] with s hs hCl hDer hsT
  have hsGt : t < s := hsT
  have huOld : (chartAt ℂ p).symm u = γ t := (chartAt ℂ p).left_inv ht
  have hsOld : (chartAt ℂ p).symm (H s) = γ s := (chartAt ℂ p).left_inv hs
  have hMetric := hChord u (H s) (r/2) ((L+δ)^2)
    (fun z hz => (hBall' z (by simpa only [mem_closedBall,dist_eq_norm] using hz)).1)
    (fun z hz => (hBall' z (by simpa only [mem_closedBall,dist_eq_norm] using hz)).2)
    (by simpa only [mem_closedBall,dist_eq_norm] using hCl.le)
  rw [huOld,hsOld,Real.sqrt_sq (add_nonneg hL hδ.le)] at hMetric
  have hD : dist (γ s : M) (γ t : M) ≤ (L + δ) * ‖H s-u‖ := by
    rw [dist_comm]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMetric
    simpa only [ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hL hδ.le) (norm_nonneg _))] using hh
  have hMul : ‖H s-u‖ ≤ (v + δ) * (s-t) := by
    rw [slope_def_module,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hsGt.le))] at hDer
    have h' : ‖H s-u‖ / (s-t) < v + δ := by
      simpa only [div_eq_mul_inv,mul_comm] using hDer
    exact ((div_lt_iff₀ (sub_pos.mpr hsGt)).mp h').le
  calc
    _ ≤ (L + δ) * ‖H s-u‖ := hD
    _ ≤ (L + δ) * ((v + δ) * (s-t)) := mul_le_mul_of_nonneg_left hMul (add_nonneg hL hδ.le)
    _ = ((L + δ) * (v + δ)) * (s-t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hErr (sub_nonneg.mpr hsGt.le)

/-- The right metric speed bound in the genuine infinite filled metric,
with the same original complex chart and physical tangent norm. -/
theorem group_filled_chart_right_speed_bound
    (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (p : FilledPoint G) (γ : ℝ → FilledPoint G)
    (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source) (hγ : ContinuousAt γ t)
    (hDiff : DifferentiableAt ℝ ((chartAt ℂ p) ∘ γ) t) :
    letI := groupMetric G
    ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      dist (γ s) (γ t) ≤
        (Real.sqrt (groupPointCoefficient G p (chartAt ℂ p (γ t))) *
          ‖deriv ((chartAt ℂ p) ∘ γ) t‖ + ε) * (s-t) := by
  let := groupMetric G
  apply right_chart_speed_of_chord_bound p (groupPointCoefficient G p)
    (groupPointCoefficient_positive G p)
    (fun z hz => ((groupPointCoefficient_smoothOn G p).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds hz)).continuousAt) ?_ γ t ht hγ hDiff
  intro u v R K hT hW hv
  rw [← edist_dist,groupMetric_edist G]
  exact group_intrinsicEDist_le_chart_chord G p u v R K (fun z hz => hT hz) hW hv

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A local coordinate derivative bounds the right metric speed in the
original filled metric, using its actual tensor at the point. -/
theorem actual_filled_chart_right_speed_bound
    (o p : FilledPoint C.lift.group) (γ : ℝ → FilledPoint C.lift.group)
    (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source) (hγ : ContinuousAt γ t)
    (hDiff : DifferentiableAt ℝ ((chartAt ℂ p) ∘ γ) t) :
    let X := sourcePointed C o
    letI : MetricSpace X := X.metric
    ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      dist (γ s : X) (γ t : X) ≤
        (Real.sqrt (pointCoefficient C p (chartAt ℂ p (γ t))) *
          ‖deriv ((chartAt ℂ p) ∘ γ) t‖ + ε) * (s-t) := by
  intro X
  let := X.metric
  let G := sourceGeometry C o
  apply right_chart_speed_of_chord_bound p (pointCoefficient C p) (pointCoefficient_positive C p)
    (fun z hz => ((pointCoefficient_smoothOn C p).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds hz)).continuousAt) ?_ γ t ht hγ hDiff
  intro u v R K hT hW hv
  rw [G.metric_eq]
  exact intrinsicEDist_le_straight_chart C p u v R K
    (fun z hz => hT (by simpa only [mem_closedBall,dist_eq_norm] using hz))
    (fun z hz => hW z (by simpa only [mem_closedBall,dist_eq_norm] using hz))
    (by simpa only [mem_closedBall,dist_eq_norm] using hv)

end WP.V5.Spectral.ActualFilledNormal
