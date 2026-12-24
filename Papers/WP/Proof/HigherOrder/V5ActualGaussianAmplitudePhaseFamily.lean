import Papers.WP.Proof.HigherOrder.V5SourceGaussianTiltDomain

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The actual phase and amplitude ratio use one fold chart and one kernel
unit family throughout a common neighborhood of the full Gaussian segment. -/
lemma actual_gaussian_amplitude_phase_family (p : ℕ) (ν : ℝ) (hν : 0 < ν)
    (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) :
    ∃ Dθ : Set ℂ, ∃ Q : ℂ → ℂ,
      (∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ Dθ) ∧ AnalyticOnNhd ℂ Q Dθ ∧ Q 0=1 ∧
      (∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ)) ∧
      ∃ F : ActualGaussianUnits (y₀-densityY ν), ∃ V : Set ℂ,
        IsOpen V ∧ Convex ℝ V ∧ (∀ Y ∈ Icc (densityY ν) y₀, (Y:ℂ) ∈ V) ∧
        V ⊆ Ω ∧ V ⊆ F.parameterDomain ∧ ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
          AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
          AnalyticOnNhd ℂ (F.phase q) (V ×ˢ Metric.ball 0 r) ∧
          AnalyticOnNhd ℂ (F.amplitudeRatio Q p q) (V ×ˢ Metric.ball 0 r) ∧
          (∀ Y ∈ V, q (Y,0)=1 ∧ F.phase q (Y,0)=0 ∧
            deriv (fun u : ℂ => F.phase q (Y,u)) 0=0 ∧
            iteratedDeriv 2 (fun u : ℂ => F.phase q (Y,u)) 0=-1) ∧
          (∀ Y ∈ V, F.amplitudeRatio Q p q (Y,0)=1) ∧
          (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r, ‖F.amplitudeRatio Q p q (Y,u)‖ ≤ 2) ∧
          ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
            q (Y,u) ≠ 0 ∧ q (Y,u) ∈ Complex.slitPlane ∧
            X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
              X Y*Complex.exp (Complex.I*u*F.inverseVariance Y) ∧
            (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω ∩ F.parameterDomain := by
  obtain ⟨Dθ,_hDθ,_hconvθ,hcoverθ,Q,hQ,hQ0,hQphys,_hQpos⟩ := actual_global_theta_unit
  obtain ⟨ha,_hmean⟩ := gaussian_parameter_segment_mean_lower ν hν
  obtain ⟨F,V₀,hV₀,_hconv₀,hcover₀,hV₀Ω,hV₀F,R₀,hR₀,q,hq,hA,hjet,hfold⟩ :=
    actual_gaussian_phase_family (densityY ν) ha.1 ha.2 Ω hΩ
      (fun Y hY => hcover Y ⟨ha.1.le.trans hY.1,hY.2⟩)
  let K : Set ℂ := Complex.ofReal '' Icc (densityY ν) y₀
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ V₀ ∧ v.2 ∈ Metric.ball (0:ℂ) R₀ ∧
      AnalyticAt ℂ (F.amplitudeRatio Q p q) v ∧
      ‖F.amplitudeRatio Q p q v‖ ≤ 2 ∧ F.amplitudeRatio Q p q (v.1,0)=1 := by
    obtain ⟨t,ht,rfl⟩ := hY
    have htV := hcover₀ t ht
    have hmem : ((t:ℂ),(0:ℂ)) ∈ V₀ ×ˢ Metric.ball 0 R₀ := ⟨htV,Metric.mem_ball_self hR₀⟩
    obtain ⟨hamp,hamp0⟩ := actual_amplitude_ratio_at_physical (densityY ν) ha.1 F Dθ Q hcoverθ
      hQ hQ0 hQphys p q t ht (hq (t,0) hmem) (hjet t htV).1
    have hnorm : ∀ᶠ v : ℂ × ℂ in 𝓝 ((t:ℂ),0), ‖F.amplitudeRatio Q p q v‖ < 2 :=
      hamp.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [hamp0,norm_one];norm_num))
    have haxis : ∀ᶠ Z : ℂ in 𝓝 (t:ℂ), F.amplitudeRatio Q p q (Z,0)=1 := by
      have hbase : ∀ᶠ Z : ℂ in 𝓝 (t:ℂ),
          F.kernel.amplitudeUnit Q p ((y₀:ℂ)-Z) ≠ 0 := by
        obtain ⟨hab,habn⟩ := actual_amplitude_unit_at_physical F (sub_lt_self _ ha.1) Dθ Q
          hcoverθ hQ hQ0 hQphys p (y₀-t) ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 y₀⟩
        have hc : ContinuousAt (fun Z : ℂ => F.kernel.amplitudeUnit Q p ((y₀:ℂ)-Z)) (t:ℂ) :=
          (hab.comp_of_eq (analyticAt_const.sub analyticAt_id)
            (by simp only [Complex.ofReal_sub,Pi.sub_apply,id_eq])).continuousAt
        exact hc.eventually_ne (by simpa only [Complex.ofReal_sub] using habn)
      filter_upwards [hV₀.mem_nhds htV,hbase] with Z hZ hn
      simp only [ActualGaussianUnits.amplitudeRatio,(hjet Z hZ).1,Complex.log_one,mul_zero,
        Complex.exp_zero,one_mul,mul_one,div_self hn]
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 ((t:ℂ),0)) (𝓝 (t:ℂ)) :=
      continuous_fst.continuousAt.tendsto
    filter_upwards [(hV₀.prod Metric.isOpen_ball).mem_nhds hmem,hamp.eventually_analyticAt,hnorm,
      hfst.eventually haxis] with v hv ha hn hz
    exact ⟨hv.1,hv.2,ha,hn.le,hz⟩
  obtain ⟨W,hW,hKW,r,hr,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ V₀ ∧ v.2 ∈ Metric.ball (0:ℂ) R₀ ∧
      AnalyticAt ℂ (F.amplitudeRatio Q p q) v ∧
      ‖F.amplitudeRatio Q p q v‖ ≤ 2 ∧ F.amplitudeRatio Q p q (v.1,0)=1) hp
  obtain ⟨V,hV,hconv,hcoverV,hVW⟩ := gaussian_convex_segment_neighborhood (densityY ν) y₀ W hW
    (fun Y hY => hKW ⟨Y,hY,rfl⟩)
  have hVV₀ (Y : ℂ) (hY : Y ∈ V) : Y ∈ V₀ :=
    (hprop Y (hVW hY) 0 (by simpa using hr)).1
  have hpoint (Y u : ℂ) (hY : Y ∈ V) (hu : u ∈ Metric.ball (0:ℂ) r) :=
    hprop Y (hVW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
  refine ⟨Dθ,Q,hcoverθ,hQ,hQ0,hQphys,F,V,hV,hconv,hcoverV,
    (fun Y hY => hV₀Ω (hVV₀ Y hY)),(fun Y hY => hV₀F (hVV₀ Y hY)),r,hr,q,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv;have ht := hpoint v.1 v.2 hv.1 hv.2;exact hq v ⟨ht.1,ht.2.1⟩
  · intro v hv;have ht := hpoint v.1 v.2 hv.1 hv.2;exact hA v ⟨ht.1,ht.2.1⟩
  · intro v hv;exact (hpoint v.1 v.2 hv.1 hv.2).2.2.1
  · intro Y hY;exact hjet Y (hVV₀ Y hY)
  · intro Y hY;exact (hprop Y (hVW hY) 0 (by simpa using hr)).2.2.2.2
  · intro Y hY u hu;exact (hpoint Y u hY hu).2.2.2.1
  · intro Y hY u hu
    have ht := hpoint Y u hY hu
    exact hfold Y ht.1 u ht.2.1

end WP.HigherOrder.V5
