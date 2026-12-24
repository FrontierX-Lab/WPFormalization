import Papers.WP.Proof.HigherOrder.V5GaussianVariableChartGluing
import Papers.WP.Proof.HigherOrder.V5GaussianLocalFoldCharts
import Papers.WP.Proof.Analysis.ComplexKernelCalculus

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- One actual analytic X-fold chart covers the entire compact Gaussian
parameter segment, including its critical endpoint.  The ordinary chart is
constructed from actual inverses, rather than assumed as model data. -/
lemma actual_global_gaussian_fold_chart (a : ℝ) (ha : 0 ≤ a) (Ω : Set ℂ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ Ω) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ V) ∧ V ⊆ Ω ∧
      ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, q (Y,0)=1) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*((y₀:ℂ)-Y)^2)) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r, ‖q (Y,u)-1‖ < 1/2) ∧
        ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω := by
  let K : Set ℂ := Complex.ofReal '' Icc a y₀
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let G : Set ℂ := Ω ∩ {Y | complexAUnit Y ≠ 0}
  have hG : IsOpen G := hΩ.inter (isOpen_ne_fun complexAUnit_analytic.continuous continuous_const)
  have hKG : K ⊆ G := by
    rintro Y ⟨t,ht,rfl⟩
    exact ⟨hcover t ht,complexAUnit_ne_zero_physical t ⟨ha.trans ht.1,ht.2⟩⟩
  have hDX (Y : ℂ) (hY : Y ∈ G) (hneq : Y ≠ (y₀:ℂ)) : deriv X Y ≠ 0 := by
    rw [←complexAUnit_factor Y]
    exact mul_ne_zero (sub_ne_zero.mpr hneq) hY.2
  have hlocal (Y : ℂ) (hY : Y ∈ K) : ∃ q : ℂ × ℂ → ℂ,
      AnalyticAt ℂ q (Y,0) ∧ (∀ᶠ Z : ℂ in 𝓝 Y, q (Z,0)=1) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
        X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=
          X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
    by_cases he : Y=(y₀:ℂ)
    · subst Y
      obtain ⟨q,hq,_hq0,haxis,hfold⟩ := gaussian_critical_fold_chart
      exact ⟨q,hq,haxis,hfold⟩
    · obtain ⟨q,hq,_hq0,haxis,hfold⟩ := gaussian_regular_fold_chart Y
        (sub_ne_zero.mpr (Ne.symm he)) (hDX Y (hKG hY) he)
      exact ⟨q,hq,haxis,hfold⟩
  obtain ⟨V₀,hV₀,hKV₀,hV₀G,R,hR,q,hq,haxis,hfold⟩ :=
    gaussian_compact_fold_charts K G hK hG hKG hDX hlocal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ V₀ ∧ v.2 ∈ Metric.ball (0:ℂ) R ∧
      ‖q v-1‖ < 1/2 ∧ (y₀:ℂ)-((y₀:ℂ)-v.1)*q v ∈ Ω := by
    have hYV := hKV₀ hY
    have hprod : (Y,(0:ℂ)) ∈ V₀ ×ˢ Metric.ball 0 R := ⟨hYV,Metric.mem_ball_self hR⟩
    have hqa : AnalyticAt ℂ q (Y,0) := hq (Y,0) hprod
    have hq1 : q (Y,0)=1 := haxis Y hYV
    have hnorm0 : ‖q (Y,0)-1‖ < (1/2:ℝ) := by rw [hq1,sub_self,norm_zero];norm_num
    have hnorm : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), ‖q v-1‖ < 1/2 :=
      (hqa.continuousAt.sub continuousAt_const).norm.tendsto.eventually (eventually_lt_nhds hnorm0)
    have hJ : ContinuousAt (fun v : ℂ × ℂ => (y₀:ℂ)-((y₀:ℂ)-v.1)*q v) (Y,0) :=
      continuousAt_const.sub ((continuousAt_const.sub continuous_fst.continuousAt).mul hqa.continuousAt)
    have hJ0 : (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,0)=Y := by rw [hq1,mul_one];ring
    have hJpoint : (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,0) ∈ Ω := by
      rw [hJ0]
      exact (hKG hY).1
    have hJΩ : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), (y₀:ℂ)-((y₀:ℂ)-v.1)*q v ∈ Ω :=
      hJ.eventually (hΩ.mem_nhds hJpoint)
    filter_upwards [(hV₀.prod Metric.isOpen_ball).mem_nhds hprod,hnorm,hJΩ] with v hv hn hj
    exact ⟨hv.1,hv.2,hn,hj⟩
  obtain ⟨W,hW,hKW,r,hr,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ V₀ ∧ v.2 ∈ Metric.ball (0:ℂ) R ∧
      ‖q v-1‖ < 1/2 ∧ (y₀:ℂ)-((y₀:ℂ)-v.1)*q v ∈ Ω) hp
  obtain ⟨V,hV,hconv,hcoverV,hVW⟩ := gaussian_convex_segment_neighborhood a y₀ W hW
    (fun Y hY => hKW ⟨Y,hY,rfl⟩)
  have hVV₀ (Y : ℂ) (hY : Y ∈ V) : Y ∈ V₀ :=
    (hprop Y (hVW hY) 0 (by simpa using hr)).1
  refine ⟨V,hV,hconv,hcoverV,(fun Y hY => (hV₀G (hVV₀ Y hY)).1),r,hr,q,?_,?_,?_,?_,?_⟩
  · intro v hv
    have ht := hprop v.1 (hVW hv.1) v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)
    exact hq v ⟨ht.1,ht.2.1⟩
  · intro Y hY
    exact haxis Y (hVV₀ Y hY)
  · intro Y hY u hu
    have ht := hprop Y (hVW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
    exact hfold Y ht.1 u ht.2.1
  · intro Y hY u hu
    exact (hprop Y (hVW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.2.1
  · intro Y hY u hu
    exact (hprop Y (hVW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.2.2

end WP.HigherOrder.V5
