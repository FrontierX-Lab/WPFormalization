import Papers.WP.Proof.HigherOrder.V5ActualGlobalFoldChart

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Rescaling the single actual fold chart by a single analytic variance
branch retains one product neighborhood and the original shifted domain. -/
lemma gaussian_fold_chart_rescale (a b : ℝ) (U V₀ Ω : Set ℂ)
    (hU : IsOpen U) (hV₀ : IsOpen V₀)
    (hcoverU : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ U)
    (hcoverV₀ : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ V₀)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L U)
    (R : ℝ) (hR : 0 < R) (q₀ : ℂ × ℂ → ℂ)
    (hq₀ : AnalyticOnNhd ℂ q₀ (V₀ ×ˢ Metric.ball 0 R))
    (haxis : ∀ Y ∈ V₀, q₀ (Y,0)=1)
    (hfold : ∀ Y ∈ V₀, ∀ u ∈ Metric.ball (0:ℂ) R,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q₀ (Y,u))=
        X Y*Complex.exp (Complex.I*u*((y₀:ℂ)-Y)^2))
    (hnear : ∀ Y ∈ V₀, ∀ u ∈ Metric.ball (0:ℂ) R, ‖q₀ (Y,u)-1‖ < 1/2)
    (hshift : ∀ Y ∈ V₀, ∀ u ∈ Metric.ball (0:ℂ) R,
      (y₀:ℂ)-((y₀:ℂ)-Y)*q₀ (Y,u) ∈ Ω) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) ∧ V ⊆ U ∩ V₀ ∧
      ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, q (Y,0)=1) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          q (Y,u)=q₀ (Y,u*L Y)) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*(((y₀:ℂ)-Y)^2*L Y))) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r, ‖q (Y,u)-1‖ < 1/2) ∧
        ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω := by
  let K : Set ℂ := Complex.ofReal '' Icc a b
  let T : ℂ × ℂ → ℂ × ℂ := fun v => (v.1,v.2*L v.1)
  let q : ℂ × ℂ → ℂ := fun v => q₀ (T v)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ U ∩ V₀ ∧ T v ∈ V₀ ×ˢ Metric.ball 0 R ∧ AnalyticAt ℂ q v := by
    obtain ⟨t,ht,rfl⟩ := hY
    have htU := hcoverU t ht
    have htV := hcoverV₀ t ht
    have hLa : AnalyticAt ℂ (fun v : ℂ × ℂ => L v.1) ((t:ℂ),0) :=
      (hL _ htU).comp (f := Prod.fst) (x := ((t:ℂ),(0:ℂ))) analyticAt_fst
    have hTa : AnalyticAt ℂ T ((t:ℂ),0) := analyticAt_fst.prod (analyticAt_snd.mul hLa)
    have hT0 : T ((t:ℂ),0)=((t:ℂ),0) := by simp only [T,zero_mul]
    have hqa : AnalyticAt ℂ q ((t:ℂ),0) :=
      (hq₀ ((t:ℂ),0) ⟨htV,Metric.mem_ball_self hR⟩).comp_of_eq hTa hT0
    have hmem : ∀ᶠ v : ℂ × ℂ in 𝓝 ((t:ℂ),0), T v ∈ V₀ ×ˢ Metric.ball 0 R :=
      hTa.continuousAt.eventually ((hV₀.prod Metric.isOpen_ball).mem_nhds
        (by rw [hT0];exact ⟨htV,Metric.mem_ball_self hR⟩))
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 ((t:ℂ),0)) (𝓝 (t:ℂ)) :=
      continuous_fst.continuousAt.tendsto
    filter_upwards [hfst.eventually ((hU.inter hV₀).mem_nhds ⟨htU,htV⟩),
      hmem,hqa.eventually_analyticAt] with v hv hm ha
    exact ⟨hv,hm,ha⟩
  obtain ⟨W,hW,hKW,r,hr,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ U ∩ V₀ ∧ T v ∈ V₀ ×ˢ Metric.ball 0 R ∧ AnalyticAt ℂ q v) hp
  obtain ⟨V,hV,hconv,hcoverV,hVW⟩ := gaussian_convex_segment_neighborhood a b W hW
    (fun Y hY => hKW ⟨Y,hY,rfl⟩)
  have hVsub (Y : ℂ) (hY : Y ∈ V) : Y ∈ U ∩ V₀ :=
    (hprop Y (hVW hY) 0 (by simpa using hr)).1
  have hTmem (Y u : ℂ) (hY : Y ∈ V) (hu : u ∈ Metric.ball (0:ℂ) r) :
      u*L Y ∈ Metric.ball (0:ℂ) R :=
    (hprop Y (hVW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.1.2
  refine ⟨V,hV,hconv,hcoverV,hVsub,r,hr,q,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    exact (hprop v.1 (hVW hv.1) v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.2
  · intro Y hY
    simpa only [q,T,zero_mul] using haxis Y (hVsub Y hY).2
  · intro Y hY u hu
    rfl
  · intro Y hY u hu
    have hf := hfold Y (hVsub Y hY).2 (u*L Y) (hTmem Y u hY hu)
    change X ((y₀:ℂ)-((y₀:ℂ)-Y)*q₀ (Y,u*L Y))=_
    rw [hf]
    congr 2
    ring
  · intro Y hY u hu
    exact hnear Y (hVsub Y hY).2 (u*L Y) (hTmem Y u hY hu)
  · intro Y hY u hu
    exact hshift Y (hVsub Y hY).2 (u*L Y) (hTmem Y u hY hu)

end WP.HigherOrder.V5
