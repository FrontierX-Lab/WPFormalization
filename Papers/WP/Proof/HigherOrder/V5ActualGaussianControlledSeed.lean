import Papers.WP.Proof.HigherOrder.V5GaussianActualCoefficientControl

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

def GaussianGeometricControl {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) : Prop :=
  ∀ Y ∈ D.domain, ∀ u : ℂ, ‖u‖ < 4*D.radius →
    ‖D.morseInverse (Y,u)‖ ≤ 2*‖u‖ ∧
    ‖gaussianNormalizingW D.phase (Y,u)‖ ≤ 2*‖u‖ ∧ ‖D.amplitudeRatio (Y,u)‖ ≤ 2

/-- One actual source witness, actual ordinary Gaussian data, true all-order
single-factorial coefficient control and useful geometric control together.
All paper-new input groups used internally have their actual producer here. -/
lemma actual_source_gaussian_controlled_seed (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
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
      ∃ D : GaussianOrdinaryData p Ω U S Bc Yc νstar, ∃ Ctilde Cn Bn : ℝ,
        GaussianActualCoefficientControl L D Bfe Ctilde Cn Bn ∧ GaussianGeometricControl D := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,⟨D₀⟩⟩ := actual_source_and_gaussian_ordinary_data P p hp
  obtain ⟨D,_hv,_hm,_hd,_hq,_hp,_ha,_hi,_hdom,hgeo⟩ :=
    gaussian_ordinary_controlled_domain p Ω U S Bc Yc νstar D₀
  obtain ⟨_hΩ,_hcover,hCfe,hBfe,hLa,hL0,_htrace,hLb⟩ := hcert.1
  let Ctilde : ℝ := 16*Cfe
  have hCtilde : 0 < Ctilde := mul_pos (by norm_num) hCfe
  have hT (s : ℕ) : AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)) :=
    gaussian_transformed_amplitude_analytic p Ω U S Bc Yc νstar D L hLa s
  have hraw (s : ℕ) : rawGaussianAmplitudeNorm L D s ≠ ⊤ ∧
      rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ)) := by
    have hb := gaussian_raw_amplitude_norm_bound p Ω U S Bc Yc νstar D L Cfe Bfe hCfe.le hBfe.le hLb hgeo s
    exact ⟨ne_of_lt hb.2,hb.1⟩
  have haxis (Y : ℂ) (hY : Y ∈ D.domain) : gaussianTransformedAmplitude L D 0 (Y,0)=1 :=
    gaussian_transformed_zero_order_axis p Ω U S Bc Yc νstar D L hL0 Y hY
  obtain ⟨E,Cn,Bn,hcontrol,hEr,hEdom,_hEv,_hEm,_hEd,_hEq,hEphase,hEamp,hEU⟩ :=
    gaussian_coefficient_control_of_proved_amplitudes p Ω U S Bc Yc νstar D L Ctilde Bfe
      hCtilde hBfe hT hraw haxis
  have hgeoE : GaussianGeometricControl E := by
    intro Y hY u hu
    have hb := hgeo Y (hEdom hY) u (by simpa only [hEr] using hu)
    simpa only [hEU,hEphase,hEamp] using hb
  exact ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,E,Ctilde,Cn,Bn,hcontrol,hgeoE⟩

end WP.HigherOrder.V5
