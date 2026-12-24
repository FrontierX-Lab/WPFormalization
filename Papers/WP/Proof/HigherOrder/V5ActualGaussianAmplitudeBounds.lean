import Papers.WP.Proof.HigherOrder.V5GaussianTransformedAmplitudeBounds

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

/-- Actual joint source/Gaussian amplitudes satisfy the original common
single-factorial G1 norm bound. The only inputs are P,p,hp; the actual marked
coefficient bounds and geometric controls are produced and discharged. -/
lemma actual_source_gaussian_amplitude_bounds (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cU : ℝ),
      0 < cU ∧
      (∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
          (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧
          x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) ∧
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      ∃ D : GaussianOrdinaryData p Ω U S Bc Yc νstar, ∃ Ctilde : ℝ, 0 < Ctilde ∧
        (∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
          (D.domain ×ˢ Metric.ball 0 (2*D.radius))) ∧
        (∀ s, rawGaussianAmplitudeNorm L D s ≠ ⊤ ∧
          rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ))) ∧
        ∀ Y ∈ D.domain, gaussianTransformedAmplitude L D 0 (Y,0)=1 := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,⟨D₀⟩⟩ := actual_source_and_gaussian_ordinary_data P p hp
  obtain ⟨D,_hv,_hm,_hd,_hq,_hp,_ha,_hi,_hdom,hgeo⟩ :=
    gaussian_ordinary_controlled_domain p Ω U S Bc Yc νstar D₀
  obtain ⟨_hΩ,_hcover,hCfe,hBfe,hLa,hL0,_htrace,hLb⟩ := hcert.1
  refine ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,D,16*Cfe,mul_pos (by norm_num) hCfe,?_,?_,?_⟩
  · intro s
    exact gaussian_transformed_amplitude_analytic p Ω U S Bc Yc νstar D L hLa s
  · intro s
    have hb := gaussian_raw_amplitude_norm_bound p Ω U S Bc Yc νstar D L Cfe Bfe hCfe.le hBfe.le hLb hgeo s
    exact ⟨ne_of_lt hb.2,hb.1⟩
  · intro Y hY
    exact gaussian_transformed_zero_order_axis p Ω U S Bc Yc νstar D L hL0 Y hY

end WP.HigherOrder.V5
