import Papers.WP.Proof.HigherOrder.V5GaussianCompleteMorseGeometry

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Joint actual kernel/fold/phase/Morse geometry, on precisely the common
outer4r and inner2r domains. Amplitude and source traces are separate later
obligations; no own Gevrey or error conclusion is assumed here. -/
lemma actual_gaussian_morse_family (a : ℝ) (ha : 0 < a) (hay : a < y₀)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ Ω) :
    ∃ F : ActualGaussianUnits (y₀-a), ∃ V : Set ℂ,
      IsOpen V ∧ Convex ℝ V ∧ (∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ V) ∧
      V ⊆ Ω ∧ V ⊆ F.parameterDomain ∧ ∃ r : ℝ, 0 < r ∧
      ∃ q Uinv : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ (F.phase q) (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ (gaussianSecondQuotient (F.phase q)) (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ (gaussianNormalizingW (F.phase q)) (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ Uinv (V ×ˢ Metric.ball 0 (4*r)) ∧
        (∀ Y ∈ V, q (Y,0)=1 ∧ F.phase q (Y,0)=0 ∧
          deriv (fun u : ℂ => F.phase q (Y,u)) 0=0 ∧
          iteratedDeriv 2 (fun u : ℂ => F.phase q (Y,u)) 0=-1 ∧
          gaussianSecondQuotient (F.phase q) (Y,0)=-(1/2:ℂ) ∧
          Uinv (Y,0)=0 ∧ deriv (fun w : ℂ => Uinv (Y,w)) 0=1 ∧
          gaussianNormalizingW (F.phase q) (Y,0)=0 ∧
          deriv (fun u : ℂ => gaussianNormalizingW (F.phase q) (Y,u)) 0=1) ∧
        (∀ Y ∈ V, ∀ u : ℂ, ‖u‖ < 4*r →
          q (Y,u) ≠ 0 ∧ q (Y,u) ∈ Complex.slitPlane ∧
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*F.inverseVariance Y) ∧
          (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω ∩ F.parameterDomain ∧
          F.phase q (Y,u)=u^2*gaussianSecondQuotient (F.phase q) (Y,u)) ∧
        ∀ Y ∈ V, ∀ w : ℂ, ‖w‖ < 2*r →
          ‖Uinv (Y,w)‖ < 4*r ∧ ‖gaussianNormalizingW (F.phase q) (Y,w)‖ < 4*r ∧
          gaussianNormalizingW (F.phase q) (Y,Uinv (Y,w))=w ∧
          Uinv (Y,gaussianNormalizingW (F.phase q) (Y,w))=w ∧
          F.phase q (Y,Uinv (Y,w))=-w^2/2 := by
  obtain ⟨F,V₀,hV₀,_hconv₀,hcover₀,hV₀Ω,hV₀F,R₀,hR₀,q,hq,hA,hjets,hfold⟩ :=
    actual_gaussian_phase_family a ha hay Ω hΩ hcover
  obtain ⟨V,hV,hconv,hcoverV,hVV₀,r,hr,Uinv,hangle,hA',hQ',hW',hU',haxes,hinv⟩ :=
    gaussian_complete_morse_geometry a y₀ V₀ hV₀ hcover₀ R₀ hR₀ (F.phase q) hA
      (fun Y hY => (hjets Y hY).2)
  have hq' : AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 (4*r)) := by
    intro v hv
    exact hq v ⟨hVV₀ hv.1,hangle v.1 hv.1 v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  refine ⟨F,V,hV,hconv,hcoverV,(fun Y hY => hV₀Ω (hVV₀ hY)),
    (fun Y hY => hV₀F (hVV₀ hY)),r,hr,q,Uinv,hq',hA',hQ',hW',hU',?_,?_,hinv⟩
  · intro Y hY
    have hj := hjets Y (hVV₀ hY)
    have hu := haxes Y hY
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,
      gaussian_second_quotient_axis (F.phase q) Y hj.2.2.2,
      hu.1,hu.2.1,hu.2.2.1,hu.2.2.2⟩
  · intro Y hY u hu
    have hf := hfold Y (hVV₀ hY) u (hangle Y hY u hu)
    exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,
      gaussian_second_quotient_factor V₀ R₀ (F.phase q) hA
        (fun Y hY => ⟨(hjets Y hY).2.1,(hjets Y hY).2.2.1⟩)
        Y (hVV₀ hY) u (hangle Y hY u hu)⟩

end WP.HigherOrder.V5
