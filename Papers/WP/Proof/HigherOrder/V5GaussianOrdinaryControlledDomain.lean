import Papers.WP.Proof.HigherOrder.V5ActualSourceGaussianOrdinary

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Compactness tightens an already genuine ordinary Gaussian family while
retaining all its actual functions and source traces. Uniform geometric
bounds are proved conclusions, not additional ordinary-data fields. -/
lemma gaussian_ordinary_controlled_domain (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) :
    ∃ E : GaussianOrdinaryData p Ω U S Bc Yc ν,
      E.invSqrtVariance=D.invSqrtVariance ∧ E.scaledMean=D.scaledMean ∧ E.invDensity=D.invDensity ∧
      E.q=D.q ∧ E.phase=D.phase ∧ E.amplitudeRatio=D.amplitudeRatio ∧ E.morseInverse=D.morseInverse ∧
      E.domain ⊆ D.domain ∧
      ∀ Y ∈ E.domain, ∀ u : ℂ, ‖u‖ < 4*E.radius →
        ‖E.morseInverse (Y,u)‖ ≤ 2*‖u‖ ∧
        ‖gaussianNormalizingW E.phase (Y,u)‖ ≤ 2*‖u‖ ∧ ‖E.amplitudeRatio (Y,u)‖ ≤ 2 := by
  let a : ℝ := densityY ν
  let W : ℂ × ℂ → ℂ := gaussianNormalizingW D.phase
  have haxisW (Y : ℂ) (hY : Y ∈ D.domain) :
      W (Y,0)=0 ∧ deriv (fun u : ℂ => W (Y,u)) 0=1 ∧
      D.morseInverse (Y,0)=0 ∧ deriv (fun u : ℂ => D.morseInverse (Y,u)) 0=1 := by
    have hx := D.axis_normalization Y hY
    exact ⟨hx.2.2.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.2.2,
      hx.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.1⟩
  obtain ⟨V₁,hV₁,_hconv₁,hcover₁,hV₁D,s,hs,hlinear⟩ := gaussian_compact_pair_linear_bounds
    a y₀ D.domain D.domain_open D.covers_segment (4*D.radius) (mul_pos (by norm_num) D.radius_pos) W D.morseInverse
      D.normalizer_analytic D.inverse_analytic haxisW
  let K : Set ℂ := Complex.ofReal '' Icc a y₀
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ V₁ ∧ v.2 ∈ Metric.ball (0:ℂ) s ∧ ‖D.amplitudeRatio v‖ ≤ 2 := by
    obtain ⟨t,ht,rfl⟩ := hY
    have htV := hcover₁ t ht
    have htD := hV₁D htV
    have ha : AnalyticAt ℂ D.amplitudeRatio ((t:ℂ),0) :=
      D.ratio_analytic (t,0) ⟨htD,Metric.mem_ball_self (mul_pos (by norm_num) D.radius_pos)⟩
    have ha0 : D.amplitudeRatio ((t:ℂ),0)=1 := (D.axis_normalization t htD).2.2.2.2.1
    have hnorm : ∀ᶠ v : ℂ × ℂ in 𝓝 ((t:ℂ),0), ‖D.amplitudeRatio v‖ < 2 :=
      ha.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [ha0,norm_one];norm_num))
    filter_upwards [(hV₁.prod Metric.isOpen_ball).mem_nhds ⟨htV,Metric.mem_ball_self hs⟩,hnorm] with v hv hn
    exact ⟨hv.1,hv.2,hn.le⟩
  obtain ⟨B,hB,hKB,t,ht,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ V₁ ∧ v.2 ∈ Metric.ball (0:ℂ) s ∧ ‖D.amplitudeRatio v‖ ≤ 2) hp
  obtain ⟨V,hV,hconv,hcoverV,hVB⟩ := gaussian_convex_segment_neighborhood a y₀ B hB
    (fun Y hY => hKB ⟨Y,hY,rfl⟩)
  let r : ℝ := min (t/8) (D.radius/8)
  have hr : 0 < r := lt_min (by positivity) (by have hp := D.radius_pos;positivity)
  have h4t : 4*r < t := by
    have hl : r ≤ t/8 := min_le_left _ _
    linarith only [hl,ht]
  have h2old : 2*r < 2*D.radius := by
    have hl : r ≤ D.radius/8 := min_le_right _ _
    have hd := D.radius_pos
    linarith only [hl,hd]
  have h4old : 4*r < 4*D.radius := by
    have hl : r ≤ D.radius/8 := min_le_right _ _
    have hd := D.radius_pos
    linarith only [hl,hd]
  have hVD (Y : ℂ) (hY : Y ∈ V) : Y ∈ D.domain :=
    hV₁D (hprop Y (hVB hY) 0 (by simpa using ht)).1
  have hgeo (Y u : ℂ) (hY : Y ∈ V) (hu : ‖u‖ < 4*r) :
      ‖D.morseInverse (Y,u)‖ ≤ 2*‖u‖ ∧ ‖W (Y,u)‖ ≤ 2*‖u‖ ∧ ‖D.amplitudeRatio (Y,u)‖ ≤ 2 := by
    have hp := hprop Y (hVB hY) u (hu.trans h4t)
    have hb := hlinear Y hp.1 u hp.2.1
    exact ⟨hb.2.2,hb.2.1,hp.2.2⟩
  have hsub : V ×ˢ Metric.ball (0:ℂ) (4*r) ⊆ D.domain ×ˢ Metric.ball 0 (4*D.radius) := by
    intro v hv
    exact ⟨hVD v.1 hv.1,by
      change dist v.2 0 < 4*D.radius
      exact hv.2.trans h4old⟩
  let E : GaussianOrdinaryData p Ω U S Bc Yc ν := {
    D with
      domain := V
      radius := r
      domain_open := hV
      domain_convex := hconv
      domain_subset := fun Y hY => D.domain_subset (hVD Y hY)
      covers_segment := hcoverV
      radius_pos := hr
      variance_analytic := D.variance_analytic.mono hVD
      mean_analytic := D.mean_analytic.mono hVD
      density_analytic := D.density_analytic.mono hVD
      q_analytic := D.q_analytic.mono hsub
      phase_analytic := D.phase_analytic.mono hsub
      ratio_analytic := D.ratio_analytic.mono hsub
      inverse_analytic := D.inverse_analytic.mono hsub
      normalizer_analytic := D.normalizer_analytic.mono hsub
      axis_normalization := fun Y hY => D.axis_normalization Y (hVD Y hY)
      fold_equation := fun Y hY u hu => D.fold_equation Y (hVD Y hY) u (hu.trans h4old)
      interior_trace := by
        intro Y hY
        have hx := D.interior_trace Y hY
        refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
        intro u hu
        exact hx.2.2.2 u (hu.trans h4old)
      inverse_equations := by
        intro Y hY w hw
        have hx := D.inverse_equations Y (hVD Y hY) w (hw.trans h2old)
        have hw4 : ‖w‖ < 4*r := hw.trans (by linarith only [hr])
        have hb := hgeo Y w hY hw4
        exact ⟨lt_of_le_of_lt hb.1 (by linarith only [hw]),
          lt_of_le_of_lt hb.2.1 (by linarith only [hw]),hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2⟩ }
  exact ⟨E,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hVD,fun Y hY u hu => hgeo Y u hY hu⟩

end WP.HigherOrder.V5
