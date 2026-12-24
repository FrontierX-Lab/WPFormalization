import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.OriginalMovingTrace
import Papers.WP.Proof.Spectral.Huang.FirstMoment.OriginalMovingAdditive
import Papers.WP.Proof.Spectral.ActualMovingTests.FullRegime

/-! Uniform version of the K.3 estimate at the original Huang threshold. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource
open DetectorProof NormalSourceMean
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualMovingTests SmoothCertificate
open Real Filter MeasureTheory Polynomial Set Asymptotics
open scoped _root_.Topology

private theorem uniform_trace_error_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (c : ℕ → ℝ) (hp : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g => log (1 / c g)) =o[atTop] fun g => log (g : ℝ))
    (ξ : ℕ → ℝ → ℝ) (hξ : ∀ g, ContDiff ℝ (⊤ : ℕ∞) (ξ g))
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (hScale : ∀ m, ∀ᶠ g in atTop, compactDerivativeNorm a m (ξ g) ≤ M m / (c g) ^ (2 * m)) :
    ∀ᶠ g in atTop, error a (ξ g) 0 (huangPowerDegree σ g) ≤ 1 := by
  obtain ⟨C,hC,hB⟩ := original_moving_chebyshev_rate_K2 a ha c ξ hξ M hM hScale 1 0
  obtain ⟨η,hη,hExp⟩ := inverse_scale_power_subpower c hp hLog (2*C) (by positivity) 6
  filter_upwards [hB,hp,hExp,hη.eventually_lt_const hσ,huangPowerDegree_lower σ hσ,
    (huangPowerDegree_tendsto σ hσ).eventually_ge_atTop (1:ℕ),eventually_ge_atTop (1:ℕ)]
    with g hb hcg he het hL hQ hg
  have hgR : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hle := (le_of_eq he).trans (rpow_le_rpow_of_exponent_le hgR het.le)
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv] at hle
  apply (hb _ hQ).trans
  rw [pow_one,div_le_iff₀ (by positivity),one_mul]
  have hsmall : C / (c g)^6 ≤ (huangPowerDegree σ g:ℝ) := by
    rw [mul_div_assoc] at hle
    linarith only [hL, hle]
  exact (div_le_iff₀ (by positivity)).mp hsmall

set_option maxHeartbeats 1200000 in
-- The six errors involve two jet norms, the orbital remainder and the trace integral.
/-- The same polynomial and exceptional data work for every permitted exponent.
The error constant is selected before the cusp sequence, degree exponent and test family.
Here ξ is the smooth extension of ψ / x, so the trace uses x * ξ. -/
theorem original_moving_trace_uniform_K3
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) :
    ∃ d : HuangPolynomialData G H A b, ∃ V : ActualExceptionalRealization G H A b,
      V.extension.exponent = d.degreeExponent ∧
      ∃ (c₃ : ℕ) (I bf : ℝ), 2 ≤ c₃ ∧ 0 ≤ I ∧ 0 ≤ bf ∧
        MovingFirstMomentAt G H A B W b d c₃ I bf ∧
      ∀ M : ℕ → ℝ, (∀ r, 0 ≤ M r) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ → ℕ, Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0) →
        (∀ᶠ g in atTop, 0 < cuspScale g (n g)) →
        ((fun g => log (1 / cuspScale g (n g))) =o[atTop] fun g => log (g : ℝ)) →
      ∀ σ : ℝ, 0 < σ →
        σ < min ((2 * ((max d.degreeExponent (3*c₃) : ℕ) : ℝ))⁻¹)
          (min ((6 * (d.degreeExponent : ℝ))⁻¹) (1/4)) →
      ∀ ξ : ℕ → ℝ → ℝ,
        (∀ g, ContDiff ℝ (⊤:ℕ∞) (ξ g)) →
        (∀ g x, x∈Icc 0 (1:ℝ) → ξ g x=0) →
        (∀ r, ∀ᶠ g in atTop, compactDerivativeNorm (huangMultiplierA b) r (ξ g)≤
          M r/(cuspScale g (n g))^(2*r)) →
      ∀ᶠ g in atTop,
        ∀ hg : 3≤g,
        let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
        let E := V.extension
        let a := huangMultiplierA b
        let m := 2*d.degreeExponent+2
        let Q := huangPowerDegree σ g
        let c := cuspScale g (n g)
        let D_X (X : G.Moduli g (n g) (fun _=>0)) :=
          smoothRemovedTrace A B W S R g (n g) hs X b d.length Q (fun x=>x*ξ g x)
        let T₂ := E.functional 3 (ξ g)-2*E.functional 2 (ξ g)+E.functional 1 (ξ g)
        Integrable D_X (wpProbability G g (n g)) ∧
        |(∫ X,D_X X ∂wpProbability G g (n g))-((Nat.choose (n g) 2:ℝ)/g)*T₂|≤
          C*(((g:ℝ)+(n g:ℝ)*(Q:ℝ)^2)*error a (ξ g) 0 Q+
            ((n g+1:ℝ)^2/g)*error a (ξ g) m Q+
            ((n g+1:ℝ)/g)/(c^(2*m))+
            (n g+1:ℝ)^3*(Q:ℝ)^(3*d.degreeExponent)/(g:ℝ)^2+
            ((n g+1:ℝ)^2/g)*(1/2:ℝ)^Q+
            (n g:ℝ)/(surfaceArea g (n g)*truncationHeight d.length Q)) := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ :=
    NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b p
  obtain ⟨d,V,hOrder⟩ := actual_huang_common_order_of_realization p V
  obtain ⟨c₃,Cadd,I,bf,hc₃,_,hI,hbf,hFirst,hOrb⟩ :=
    original_moving_additive_orbital G H A B W D b d
  refine ⟨d,V,hOrder,c₃,I,bf,hc₃,hI,hbf,hFirst,?_⟩
  intro M hM
  let E := V.extension
  let a := huangMultiplierA b
  let m := 2*d.degreeExponent+2
  let Z := M 0+1
  have hZ : 0≤Z := by dsimp [Z]; linarith [hM 0]
  have ha : 0<a := zero_lt_one.trans d.multiplier_gt_one
  obtain ⟨g₀,_,hProb⟩ := eventually_all_cusps_probability G
  obtain ⟨C,hC,hTrace⟩ := expected_flat_trace_distribution_budget G H A B W D b S R d E Z hZ
  let C₀ : ℝ := 2*(3*(d.coefficientBase:ℝ))^(3*d.degreeExponent)
  let C₁ := 1+Z*(1+C₀)+M m
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  have hC₁ : 1≤C₁ := by
    dsimp [C₁]
    linarith [mul_nonneg hZ (by linarith : 0≤1+C₀),hM m]
  refine ⟨C*C₁,one_le_mul_of_one_le_of_one_le hC hC₁,?_⟩
  intro n hc hp hLog σ hσ hRange ξ hξ hZero hScale
  let c (g : ℕ) := cuspScale g (n g)
  let p (g : ℕ) := shiftedChebyshevTruncation a (ξ g) (huangPowerDegree σ g)
  let D₃ := max d.degreeExponent (3*c₃)
  have hD₃ : 1 ≤ D₃ := d.degreeExponent_pos.trans (le_max_left _ _)
  have hsmall := (original_sigma_budgets _ D₃ d.degreeExponent_pos hD₃ σ hRange).1
  have ht := original_huang_domain_eventually n σ hσ D₃ hsmall hc hp hLog Cadd 1 g₀
  have he := uniform_trace_error_zero ha hσ c hp hLog ξ hξ M hM hScale
  filter_upwards [ht,he,hScale 0,hScale m,hp] with g ht he hNorm₀ hNormM hcg
  obtain ⟨hgg,hnn,hQ₁,hThreshold⟩ := ht
  have hn : 1 ≤ n g := le_trans (le_max_left _ _) hnn
  have hg₀ : g₀ ≤ g := le_trans (le_max_right _ _) hgg
  intro hg
  dsimp only
  let Q := huangPowerDegree σ g
  let e₀ := error a (ξ g) 0 Q
  let eₘ := error a (ξ g) m Q
  let hlow := M m/(c g)^(2*m)
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hDegree := times_X_natDegree a (ξ g) Q hQ₁
  have hApprox (x : ℝ) (hx : x∈Icc 0 a) : |(p g).eval x-ξ g x|≤e₀ :=
    error_sup a _ (hξ g) Q x hx
  have hNorm : HuangPolynomialBound b (p g) Z := by
    refine ⟨hZ,fun x hx => ?_⟩
    have hx0 := (abs_le_zero_norm a (ξ g) (hξ g) x hx).trans (by simpa using hNorm₀)
    have ht := abs_sub_le ((p g).eval x) (ξ g x) 0
    simp only [sub_zero] at ht
    exact ht.trans (add_le_add (hApprox x hx) hx0 |>.trans (by dsimp [Z]; linarith))
  have hOrder' : 2*E.exponent+2=m := by dsimp [m,E]; rw [hOrder]
  have hJet : JetBound m a (ξ g) hlow := by
    refine ⟨div_nonneg (hM m) (pow_nonneg hcg.le _),fun j hj x hx => ?_⟩
    exact (deriv_le_norm a m (ξ g) (hξ g) j hj x hx).trans hNormM
  have hErr := error_jets a ha.le (ξ g) (hξ g) m Q
  have hSupErr : 0≤e₀ := error_nonneg a ha.le (ξ g) (hξ g) 0 Q
  obtain ⟨hDomain,_,_,hRem⟩ := hOrb g (n g) Q hn hQ₁ hThreshold
  obtain ⟨_,hBase,_⟩ := hFirst g (n g) hn hDomain
  obtain ⟨hI,hTr⟩ := hTrace g (n g) Q hg hn hQ₁ (hProb g hg₀ (n g)) (ξ g) (hξ g)
    (hZero g) (p g) e₀ eₘ hlow hSupErr hDegree hNorm hApprox
    (by rwa [hOrder']) (by rwa [hOrder'])
    (by simpa only [huangOrbitalRemainder,Finset.Icc_eq_empty (by decide : ¬ 1 ≤ (0:ℕ)),
      Finset.sum_empty,sub_zero] using hBase)
  refine ⟨hI,hTr.trans ?_⟩
  have hRemainder := (hRem (p g) hDegree).2.trans (mul_le_mul_of_nonneg_left
    (huangPolynomialNorm_le b (p g) Z ha.le hNorm) (by positivity))
  let A₁ := ((g:ℝ)+(n g:ℝ)*(Q:ℝ)^2)*e₀
  let A₂ := ((n g+1:ℝ)^2/g)*eₘ
  let A₃ := ((n g+1:ℝ)/g)/(c g)^(2*m)
  let A₄ := (n g+1:ℝ)^3*(Q:ℝ)^(3*d.degreeExponent)/(g:ℝ)^2
  let A₅ := ((n g+1:ℝ)^2/g)*(1/2:ℝ)^Q
  let A₆ := (n g:ℝ)/(surfaceArea g (n g)*truncationHeight d.length Q)
  have hRemainder' : huangPolynomialRemainder G H A b g (n g) Q (p g) d.length ≤
      (C₀*A₄+A₅)*Z := by
    apply hRemainder.trans_eq
    dsimp only [C₀,A₄,A₅]
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    push_cast
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
    ring
  have hA₁ : 0≤A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0≤A₂ := by have := hErr.1; dsimp only [A₂]; positivity
  have hA₃ : 0≤A₃ := by dsimp only [A₃]; positivity
  have hA₄ : 0≤A₄ := by dsimp only [A₄]; positivity
  have hA₅ : 0≤A₅ := by dsimp only [A₅]; positivity
  have hA₆ : 0≤A₆ := by
    have hArea := surfaceArea_pos g (n g) hg
    have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
    dsimp only [A₆]
    positivity
  have hLow : ((n g+1:ℝ)/g)*hlow = (M m)*A₃ := by dsimp only [hlow,A₃]; ring
  change C*(A₁+huangPolynomialRemainder G H A b g (n g) Q (p g) d.length+A₆+A₂+
    ((n g+1:ℝ)/g)*hlow) ≤ (C*C₁)*(A₁+A₂+A₃+A₄+A₅+A₆)
  rw [hLow]
  apply (mul_le_mul_of_nonneg_left
    (show A₁+huangPolynomialRemainder G H A b g (n g) Q (p g) d.length+A₆+A₂+M m*A₃ ≤
      A₁+(C₀*A₄+A₅)*Z+A₆+A₂+M m*A₃ by linarith only [hRemainder'])
    (zero_le_one.trans hC)).trans
  rw [mul_assoc C C₁]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  have hJ : C₀*Z≤C₁ ∧ Z≤C₁ ∧ M m≤C₁ := by
    dsimp only [C₁]
    constructor
    · nlinarith [hM m]
    · constructor <;> nlinarith [hM m,mul_nonneg hC₀ hZ]
  nlinarith only [mul_le_mul_of_nonneg_right hC₁ hA₁,mul_le_mul_of_nonneg_right hC₁ hA₂,
    mul_le_mul_of_nonneg_right hC₁ hA₆,mul_le_mul_of_nonneg_right hJ.1 hA₄,
    mul_le_mul_of_nonneg_right hJ.2.1 hA₅,mul_le_mul_of_nonneg_right hJ.2.2 hA₃]

end WP.V5.Spectral.ActualMeanCorrection
