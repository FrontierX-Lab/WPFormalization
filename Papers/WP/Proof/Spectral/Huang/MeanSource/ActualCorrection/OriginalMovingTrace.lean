import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.FlatTraceBudget
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.CommonOrder
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingWeightedMean
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon

/-! The varying smooth-test estimate (K.3) with the actual Chebyshev errors. -/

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

/-- The original (K.2) error for each fixed Chebyshev and jet order. -/
theorem original_moving_chebyshev_rate_K2 (a : ℝ) (ha : 0 < a) (c : ℕ → ℝ)
    (ξ : ℕ → ℝ → ℝ) (hξ : ∀ g, ContDiff ℝ (⊤ : ℕ∞) (ξ g))
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (hScale : ∀ m, ∀ᶠ g in atTop, compactDerivativeNorm a m (ξ g) ≤ M m / (c g) ^ (2 * m))
    (K m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ g in atTop, ∀ Q : ℕ, 1≤Q →
      error a (ξ g) m Q ≤ C/((Q:ℝ)^K*(c g)^(2*(K+2*m+2))) := by
  obtain ⟨C,hC,h⟩ := Chebyshev.Classical.smooth_chebyshev_approximation a ha K m
  let r := K+2*m+2
  refine ⟨C*(M r+1),mul_pos hC (by linarith [hM r]),?_⟩
  filter_upwards [hScale r] with g hg Q hQ
  have hr := h (ξ g) (hξ g) Q hQ
  have hMain : error a (ξ g) m Q ≤ C*compactDerivativeNorm a r (ξ g)/(Q:ℝ)^K := by
    simpa only [error, r, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm] using hr
  calc
    _ ≤ C*compactDerivativeNorm a r (ξ g)/(Q:ℝ)^K := hMain
    _ ≤ (C*(M r/(c g)^(2*r)))/(Q:ℝ)^K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hC.le) (by positivity)
    _ = C*M r/((Q:ℝ)^K*(c g)^(2*r)) := by
      rw [mul_div_assoc,div_div,mul_comm ((c g)^(2*r)),←mul_div_assoc]
    _ ≤ _ := by
      have hDen : 0≤(Q:ℝ)^K*(c g)^(2*r) := by rw [pow_mul]; positivity
      exact div_le_div_of_nonneg_right (by nlinarith [hC.le]) hDen

private theorem moving_physical_approximation_small {a : ℝ} (ha : 0 < a)
    {σ : ℝ} (hσ : 0 < σ) (c : ℕ → ℝ)
    (hp : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g => log (1 / c g)) =o[atTop] fun g => log (g : ℝ))
    (ξ : ℕ → ℝ → ℝ) (hξ : ∀ g, ContDiff ℝ (⊤ : ℕ∞) (ξ g))
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (hScale : ∀ m, ∀ᶠ g in atTop, compactDerivativeNorm a m (ξ g) ≤ M m / (c g) ^ (2 * m)) :
    ∀ᶠ g in atTop, error a (ξ g) 0 (huangPowerDegree σ g)≤1 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/σ)
  have hK' : 2<σ*K := (div_lt_iff₀ hσ).mp hK |>.trans_eq (mul_comm _ _)
  obtain ⟨C,hC,hB⟩  := original_moving_chebyshev_rate_K2 a ha c ξ hξ M hM hScale K 0
  let p : ℕ := 2*(K+2*0+2)
  obtain ⟨η,hη,hExp⟩ := inverse_scale_power_subpower c hp hLog C hC p
  have hLim : Tendsto (fun g : ℕ => (2:ℝ)^K*(g:ℝ)^(1-σ*K)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by linarith : 0<σ*K-1)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,neg_sub,mul_zero] using hh.const_mul ((2:ℝ)^K)
  filter_upwards [hB,hp,hExp,hη.eventually_lt_const zero_lt_one,
    huangPowerDegree_lower σ hσ,(huangPowerDegree_tendsto σ hσ).eventually_ge_atTop (1:ℕ),
    eventually_ge_atTop (1:ℕ),hLim.eventually_lt_const zero_lt_one]
    with g hB hgC hExp hη hQ hQ₀ hg₁ hFin
  have hgR : 1≤(g:ℝ) := by exact_mod_cast hg₁
  have hg₀ : 0<(g:ℝ) := zero_lt_one.trans_le hgR
  have hcQ : 0<(g:ℝ)^σ/2 := by positivity
  have hP : (g:ℝ)^(η g)≤(g:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hgR hη.le
  calc
    _ ≤ C/((huangPowerDegree σ g:ℝ)^K*(c g)^p) := hB _ hQ₀
    _ = (g:ℝ)^(η g)/(huangPowerDegree σ g:ℝ)^K := by
      rw [←hExp,zpow_neg,zpow_natCast,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (g:ℝ)/(huangPowerDegree σ g:ℝ)^K :=
      div_le_div_of_nonneg_right hP (by positivity)
    _ ≤ (g:ℝ)/((g:ℝ)^σ/2)^K :=
      div_le_div_of_nonneg_left hg₀.le (pow_pos hcQ _) (pow_le_pow_left₀ hcQ.le hQ _)
    _ = (2:ℝ)^K*(g:ℝ)^(1-σ*K) := by
      rw [div_pow,div_div_eq_mul_div,←rpow_mul_natCast hg₀.le,rpow_sub hg₀,rpow_one]
      ring
    _ ≤ 1 := hFin.le

/-- The original K.1 moving-trace bound in the weak moving-waist range.
The degree and both errors are the actual degree and closed-interval jet
norms. The same D₀ controls the orbital bound and the weighted order. -/
theorem original_moving_trace_approximation_K1
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g => log (1 / cuspScale g (n g))) =o[atTop] fun g => log (g : ℝ)) :
    ∃ d : HuangPolynomialData G H A b, ∃ V : ActualExceptionalRealization G H A b,
      V.extension.exponent=d.degreeExponent ∧ ∃ σ : ℝ, 0<σ ∧
        3*σ*d.degreeExponent<1/2 ∧
      ∀ (ξ : ℕ → ℝ → ℝ) (M : ℕ → ℝ),
        (∀ g, ContDiff ℝ (⊤:ℕ∞) (ξ g)) →
        (∀ g x, x∈Icc 0 (1:ℝ) → ξ g x=0) →
        (∀ r, 0≤M r) →
        (∀ r, ∀ᶠ g in atTop, compactDerivativeNorm (huangMultiplierA b) r (ξ g)≤
          M r/(cuspScale g (n g))^(2*r)) →
      ∃ C : ℝ, 1≤C ∧ ∀ᶠ g in atTop,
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
  obtain ⟨σ,hσ,hσD,hPoly⟩ :=
    NormalSourceMean.critical_actual_polynomial_trace_fixed_data G H A B W D b d 1 (by norm_num)
  refine ⟨d,V,hOrder,σ,hσ,hσD,?_⟩
  intro ξ M hξ hZero hM hScale
  let E := V.extension
  let a := huangMultiplierA b
  let c (g : ℕ) := cuspScale g (n g)
  let m := 2*d.degreeExponent+2
  let p (g : ℕ) := shiftedChebyshevTruncation a (ξ g) (huangPowerDegree σ g)
  let Z := M 0+1
  have hZ : 0≤Z := by dsimp [Z]; linarith [hM 0]
  have ha : 0<a := zero_lt_one.trans d.multiplier_gt_one
  have hBase := NormalSourceMean.critical_actual_base_orbital_bound G H A B W D b d 1 (by norm_num)
  have hEnv := critical_cusp_envelope n 0 1 hc (by norm_num)
  have hN := weak_moving_cusps_tendsto n hp hLog
  have hQ := huangPowerDegree_tendsto σ hσ
  have he := moving_physical_approximation_small ha hσ c hp hLog ξ hξ M hM hScale
  obtain ⟨g₀,_,hProb⟩ := eventually_all_cusps_probability G
  obtain ⟨C,hC,hTrace⟩ := expected_flat_trace_distribution_budget G H A B W D b S R d E Z hZ
  let C₀ : ℝ := 2*(3*(d.coefficientBase:ℝ))^(3*d.degreeExponent)
  let C₁ := 1+Z*(1+C₀)+M m
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  have hC₁ : 1≤C₁ := by
    dsimp [C₁]
    linarith [mul_nonneg hZ (by linarith : 0≤1+C₀),hM m]
  refine ⟨C*C₁,one_le_mul_of_one_le_of_one_le hC hC₁,?_⟩
  filter_upwards [hPoly,hBase,hEnv,hN.eventually_ge_atTop (1:ℕ),eventually_ge_atTop g₀,
    hQ.eventually_ge_atTop (2:ℕ),he,hScale 0,hScale m,hp]
    with g hPoly hBase hEnv hn hg₀ hQ he hNorm₀ hNormM hcg
  intro hg
  dsimp only
  let Q := huangPowerDegree σ g
  let e₀ := error a (ξ g) 0 Q
  let eₘ := error a (ξ g) m Q
  let hlow := M m/(c g)^(2*m)
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁ : 1≤Q := by omega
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
  obtain ⟨hI,hTr⟩ := hTrace g (n g) Q hg hn hQ₁ (hProb g hg₀ (n g)) (ξ g) (hξ g)
    (hZero g) (p g) e₀ eₘ hlow hSupErr hDegree hNorm hApprox
    (by rwa [hOrder']) (by rwa [hOrder']) (hBase (n g) hEnv)
  refine ⟨hI,hTr.trans ?_⟩
  have hRemainder := hPoly (n g) Q (p g) Z hn hQ (huangPowerDegree_upper σ g) hEnv hDegree hNorm
  let A₁ := ((g:ℝ)+(n g:ℝ)*(Q:ℝ)^2)*e₀
  let A₂ := ((n g+1:ℝ)^2/g)*eₘ
  let A₃ := ((n g+1:ℝ)/g)/(c g)^(2*m)
  let A₄ := (n g+1:ℝ)^3*(Q:ℝ)^(3*d.degreeExponent)/(g:ℝ)^2
  let A₅ := ((n g+1:ℝ)^2/g)*(1/2:ℝ)^Q
  let A₆ := (n g:ℝ)/(surfaceArea g (n g)*truncationHeight d.length Q)
  have hRemainder' : huangPolynomialRemainder G H A b g (n g) Q (p g) d.length ≤
      (C₀*A₄+A₅)*Z := by
    apply hRemainder.trans_eq
    dsimp only [criticalPolynomialError,C₀,A₄,A₅]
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
