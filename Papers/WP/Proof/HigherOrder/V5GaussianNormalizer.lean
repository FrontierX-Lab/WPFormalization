import Papers.WP.Proof.HigherOrder.V5GaussianSecondQuotientAnalytic

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_normalizer_square (V : Set ℂ) (r : ℝ) (A : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjet : ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0)
    (Y : ℂ) (hY : Y ∈ V) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) r) :
    (gaussianNormalizingW A (Y,u))^2=-2*A (Y,u) := by
  rw [gaussianNormalizingW,mul_pow,complex_sqrt_sq,
    gaussian_second_quotient_factor V r A hA hjet Y hY u hu]
  ring

lemma gaussian_normalizer_axis (V : Set ℂ) (hV : IsOpen V) (r : ℝ) (hr : 0 < r)
    (A : ℂ × ℂ → ℂ) (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjet : ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) (Y : ℂ) (hY : Y ∈ V) :
    AnalyticAt ℂ (gaussianNormalizingW A) (Y,0) ∧
      gaussianNormalizingW A (Y,0)=0 ∧ deriv (fun u : ℂ => gaussianNormalizingW A (Y,u)) 0=1 := by
  have hQ := gaussian_second_quotient_analytic V hV r hr A hA hjet (Y,0) ⟨hY,Metric.mem_ball_self hr⟩
  have hunit : -2*gaussianSecondQuotient A (Y,0)=1 := by
    rw [gaussian_second_quotient_axis A Y (hjet Y hY).2.2]
    ring
  have hS : AnalyticAt ℂ (fun v : ℂ × ℂ => Complex.sqrt (-2*gaussianSecondQuotient A v)) (Y,0) :=
    (complex_sqrt_analyticAt (by rw [hunit];exact Or.inl (by norm_num))).comp
      (f := fun v : ℂ × ℂ => -2*gaussianSecondQuotient A v) (x := (Y,0))
      (analyticAt_const.mul hQ)
  refine ⟨analyticAt_snd.mul hS,by simp only [gaussianNormalizingW,zero_mul],?_⟩
  have hd : HasDerivAt (fun u : ℂ => gaussianNormalizingW A (Y,u)) 1 0 := by
    convert! (hasDerivAt_id (0:ℂ)).mul hS.curry_right.differentiableAt.hasDerivAt using 1
    simp only [id_eq,zero_mul,one_mul,add_zero,hunit,Complex.sqrt_one]
  exact hd.deriv

/-- One branch of the literal Morse normalizer on a common compact-family
product domain, with the actual square identity and normalized derivative. -/
lemma gaussian_normalizer_common_domain (a b : ℝ) (V : Set ℂ) (hV : IsOpen V)
    (hcover : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) (r : ℝ) (hr : 0 < r) (A : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjet : ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) :
    ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧
      (∀ Y ∈ Icc a b, (Y:ℂ) ∈ U) ∧ U ⊆ V ∧ ∃ R : ℝ, 0 < R ∧
      (∀ Y ∈ U, ∀ u ∈ Metric.ball (0:ℂ) R, u ∈ Metric.ball (0:ℂ) r) ∧
      AnalyticOnNhd ℂ (gaussianNormalizingW A) (U ×ˢ Metric.ball 0 R) ∧
      (∀ Y ∈ U, gaussianNormalizingW A (Y,0)=0 ∧
        deriv (fun u : ℂ => gaussianNormalizingW A (Y,u)) 0=1) ∧
      ∀ Y ∈ U, ∀ u ∈ Metric.ball (0:ℂ) R,
        (gaussianNormalizingW A (Y,u))^2=-2*A (Y,u) := by
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ V ∧ v.2 ∈ Metric.ball (0:ℂ) r ∧ AnalyticAt ℂ (gaussianNormalizingW A) v := by
    obtain ⟨t,ht,rfl⟩ := hY
    have htV := hcover t ht
    have ha := (gaussian_normalizer_axis V hV r hr A hA hjet _ htV).1
    filter_upwards [(hV.prod Metric.isOpen_ball).mem_nhds ⟨htV,Metric.mem_ball_self hr⟩,
      ha.eventually_analyticAt] with v hv hwa
    exact ⟨hv.1,hv.2,hwa⟩
  obtain ⟨W,hW,hKW,R,hR,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ V ∧ v.2 ∈ Metric.ball (0:ℂ) r ∧ AnalyticAt ℂ (gaussianNormalizingW A) v) hp
  obtain ⟨U,hU,hconv,hcoverU,hUW⟩ := gaussian_convex_segment_neighborhood a b W hW
    (fun Y hY => hKW ⟨Y,hY,rfl⟩)
  have hUV (Y : ℂ) (hY : Y ∈ U) : Y ∈ V :=
    (hprop Y (hUW hY) 0 (by simpa using hR)).1
  have hball (Y : ℂ) (hY : Y ∈ U) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) R) :
      u ∈ Metric.ball (0:ℂ) r :=
    (hprop Y (hUW hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.1
  refine ⟨U,hU,hconv,hcoverU,hUV,R,hR,hball,?_,?_,?_⟩
  · intro v hv
    exact (hprop v.1 (hUW hv.1) v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.2
  · intro Y hY
    exact (gaussian_normalizer_axis V hV r hr A hA hjet Y (hUV Y hY)).2
  · intro Y hY u hu
    exact gaussian_normalizer_square V r A hA (fun Y hY => ⟨(hjet Y hY).1,(hjet Y hY).2.1⟩)
      Y (hUV Y hY) u (hball Y hY u hu)

end WP.HigherOrder.V5
