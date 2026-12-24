import Papers.WP.Proof.HigherOrder.V5GaussianDensityBoundedDomain

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.Analysis.V5 WP.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

/-- The exact analytic/coefficient part of GaussianConclusions. This is a
produced proposition, never an ordinary-geometry data field. -/
def GaussianActualCoefficientControl {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (L : ℕ → ℂ → ℂ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (Bfe Ctilde Cn Bn : ℝ) : Prop :=
  0 < Ctilde ∧ 1 ≤ Cn ∧ 1 ≤ Bn ∧
  (∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
    (D.domain ×ˢ Metric.ball 0 (2*D.radius))) ∧
  (∀ s, rawGaussianAmplitudeNorm L D s ≠ ⊤ ∧
    rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ))) ∧
  (∀ Y ∈ D.domain, gaussianTransformedAmplitude L D 0 (Y,0)=1) ∧
  (∀ n, AnalyticOnNhd ℂ (gaussianNumeratorCoefficient L D n) D.domain ∧
    AnalyticOnNhd ℂ (gaussianExtractedCandidate L D n) D.domain) ∧
  ∀ n Y, Y ∈ D.domain → ‖gaussianNumeratorCoefficient L D n Y‖+
    ‖gaussianExtractedCandidate L D n Y‖ ≤ Cn*Bn^n*(n.factorial:ℝ)

lemma gaussian_coefficient_control_of_proved_amplitudes (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (Ctilde Bfe : ℝ) (hC : 0 < Ctilde) (hB : 0 < Bfe)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≠ ⊤ ∧
      rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ)))
    (haxis : ∀ Y ∈ D.domain, gaussianTransformedAmplitude L D 0 (Y,0)=1) :
    ∃ E : GaussianOrdinaryData p Ω U S Bc Yc ν, ∃ Cn Bn : ℝ,
      GaussianActualCoefficientControl L E Bfe Ctilde Cn Bn ∧ E.radius=D.radius ∧ E.domain ⊆ D.domain ∧
        E.invSqrtVariance=D.invSqrtVariance ∧ E.scaledMean=D.scaledMean ∧ E.invDensity=D.invDensity ∧
        E.q=D.q ∧ E.phase=D.phase ∧ E.amplitudeRatio=D.amplitudeRatio ∧ E.morseInverse=D.morseInverse := by
  obtain ⟨V,hV,hconv,hcover,hsub,M,hM,hDensity⟩ := gaussian_density_bounded_subdomain p Ω U S Bc Yc ν D
  let E := gaussianRestrictOrdinaryDomain p Ω U S Bc Yc ν D V hV hconv hcover hsub
  have hT' : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L E s)
      (E.domain ×ˢ Metric.ball 0 (2*E.radius)) :=
    fun s => (hT s).mono (prod_mono hsub Subset.rfl)
  have hraw' (s : ℕ) : rawGaussianAmplitudeNorm L E s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ)) :=
    (gaussian_restrict_raw_norm_le p Ω U S Bc Yc ν D V hV hconv hcover hsub L s).trans (hraw s).2
  let Bg : ℝ := 2*max Bfe (2/E.radius^2)
  have hBg : 0 < Bg := mul_pos (by norm_num) (hB.trans_le (le_max_left _ _))
  have hnum (n : ℕ) (Y : ℂ) (hY : Y ∈ E.domain) :
      ‖gaussianNumeratorCoefficient L E n Y‖ ≤ Ctilde*Bg^n*(n.factorial:ℝ) :=
    gaussian_numerator_coefficient_gevrey_one p Ω U S Bc Yc ν E L Ctilde Bfe hC.le hB.le hT' hraw' n Y hY
  obtain ⟨Cp,Bp,hCp,hBp,hcp⟩ := GevreyOneAsymptotic.coeff_bound
    (fun x => (poissonNormalizer x)⁻¹) (poissonStirlingSeries⁻¹) poissonNormalizer_inv_gevrey_one
  let Bk : ℝ := 2*max Bg (Bp*M)
  have hBk : 0 < Bk := mul_pos (by norm_num) (hBg.trans_le (le_max_left _ _))
  have hk (n : ℕ) (Y : ℂ) (hY : Y ∈ E.domain) :
      ‖gaussianExtractedCandidate L E n Y‖ ≤ Ctilde*Cp*Bk^n*(n.factorial:ℝ) :=
    gaussian_extracted_candidate_gevrey_one p Ω U S Bc Yc ν E L Ctilde Bg Cp Bp M
      hC.le hBg.le hCp.le hBp.le hM.le hnum hcp hDensity n Y hY
  let Cn : ℝ := 1+Ctilde+Ctilde*Cp
  let Bn : ℝ := 1+Bg+Bk
  have hCn : 1 ≤ Cn := by dsimp only [Cn];nlinarith only [hC,hCp]
  have hBn : 1 ≤ Bn := by dsimp only [Bn];linarith only [hBg,hBk]
  have hBgBn : Bg ≤ Bn := by dsimp only [Bn];linarith only [hBk]
  have hBkBn : Bk ≤ Bn := by dsimp only [Bn];linarith only [hBg]
  refine ⟨E,Cn,Bn,?_,rfl,hsub,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨hC,hCn,hBn,hT',?_,?_,?_,?_⟩
  · intro s
    exact ⟨ne_of_lt ((hraw' s).trans_lt ENNReal.ofReal_lt_top),hraw' s⟩
  · intro Y hY
    exact haxis Y (hsub hY)
  · intro n
    exact ⟨gaussian_numerator_coefficient_analytic p Ω U S Bc Yc ν E L hT' n,
      gaussian_extracted_candidate_analytic p Ω U S Bc Yc ν E L hT' n⟩
  · intro n Y hY
    have hnp := pow_le_pow_left₀ hBg.le hBgBn n
    have hkp := pow_le_pow_left₀ hBk.le hBkBn n
    have hfac : 0 ≤ (n.factorial:ℝ) := Nat.cast_nonneg _
    have hCCn : Ctilde+Ctilde*Cp ≤ Cn := by dsimp only [Cn];linarith
    calc
      _ ≤ Ctilde*Bg^n*(n.factorial:ℝ)+Ctilde*Cp*Bk^n*(n.factorial:ℝ) := add_le_add (hnum n Y hY) (hk n Y hY)
      _ ≤ Ctilde*Bn^n*(n.factorial:ℝ)+Ctilde*Cp*Bn^n*(n.factorial:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnp hC.le) hfac)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkp (mul_nonneg hC.le hCp.le)) hfac)
      _ = (Ctilde+Ctilde*Cp)*Bn^n*(n.factorial:ℝ) := by ring
      _ ≤ Cn*Bn^n*(n.factorial:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCn (pow_nonneg (zero_le_one.trans hBn) n)) hfac

/-- A common actual source and the COMPLETE coefficient-control group are
produced from only the original normal assumptions, with no coefficient
or Gaussian estimate supplied as an additional input. -/
lemma actual_source_gaussian_coefficient_control (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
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
        GaussianActualCoefficientControl L D Bfe Ctilde Cn Bn := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,D,Ctilde,hCtilde,hT,hraw,haxis⟩ :=
    actual_source_gaussian_amplitude_bounds P p hp
  have hBfe : 0 < Bfe := hcert.1.2.2.2.1
  obtain ⟨E,Cn,Bn,hcontrol,_hRestriction⟩ := gaussian_coefficient_control_of_proved_amplitudes p Ω U S Bc Yc νstar D L
    Ctilde Bfe hCtilde hBfe hT hraw haxis
  exact ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,E,Ctilde,Cn,Bn,hcontrol⟩

end WP.HigherOrder.V5
