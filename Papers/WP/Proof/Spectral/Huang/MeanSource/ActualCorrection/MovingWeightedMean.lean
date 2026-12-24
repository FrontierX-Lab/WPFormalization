import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingTests
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingBudget
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Smooth

/-! The actual weighted approximation (K.3)–(K.4) at the moving scale.
The canonical eta pairing is kept until its physical model law is applied. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof NormalSourceMean
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualMovingTests
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology

private theorem moving_chebyshev_scaled_cost_bound (c : ℕ → ℝ)
    (hPos : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (σ C : ℝ) (hσ : 0 < σ) (hC : 0 < C) (K p : ℕ) :
    ∀ᶠ g : ℕ in atTop, (g:ℝ)^2*(C*(huangPowerDegree σ g:ℝ)^(-(K:ℤ))*c g^(-(p:ℤ))) ≤
      ((2:ℝ)^K)*(g:ℝ)^(3-σ*K) := by
  obtain ⟨eta,heta,heq⟩ := inverse_scale_power_subpower c hPos hLog C hC p
  filter_upwards [hPos,heq,heta.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    huangPowerDegree_lower σ hσ,eventually_ge_atTop (1:ℕ)] with g hc hEq hEta hQ hg
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hg₀ : 0 < (g:ℝ) := zero_lt_one.trans_le hg₁
  have hq : 0 < (g:ℝ)^σ/2 := div_pos (rpow_pos_of_pos hg₀ _) (by norm_num)
  have hgPow : (g:ℝ)^(eta g) ≤ (g:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hg₁ hEta.le
  calc
    _ = (g:ℝ)^2 * ((g:ℝ)^(eta g)) * (huangPowerDegree σ g:ℝ)^(-(K:ℤ)) := by rw [← hEq]; ring
    _ ≤ ((g:ℝ)^2*(g:ℝ)) * ((g:ℝ)^σ/2)^(-(K:ℤ)) := by
      rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgPow (sq_nonneg _))
        (inv_le_inv₀ (pow_pos (hq.trans_le hQ) _) (pow_pos hq _) |>.2
          (pow_le_pow_left₀ hq.le hQ _)) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (sq_nonneg _) hg₀.le)
    _ = _ := by
      rw [zpow_neg,zpow_natCast,div_pow,inv_div,←rpow_mul_natCast hg₀.le]
      have hp : (g:ℝ)^2*(g:ℝ) = (g:ℝ)^(3:ℝ) := by
        calc
          _ = (g:ℝ)^(3:ℕ) := by ring
          _ = _ := by symm; simpa only [Nat.cast_ofNat] using rpow_natCast (g:ℝ) 3
      rw [hp,rpow_sub hg₀]
      ring


private theorem moving_chebyshev_scaled_cost_tendsto (c : ℕ → ℝ)
    (hPos : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (σ C : ℝ) (hσ : 0 < σ) (hC : 0 < C) (K p : ℕ) (hK : 3 < σ*K) :
    Tendsto (fun g : ℕ => (g:ℝ)^2*(C*(huangPowerDegree σ g:ℝ)^(-(K:ℤ))*c g^(-(p:ℤ)))) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun g : ℕ => ((2:ℝ)^K)*(g:ℝ)^(3-σ*K)) atTop (𝓝 0) := by
    have hA := (tendsto_rpow_neg_atTop (sub_pos.mpr hK)).comp tendsto_natCast_atTop_atTop
    have h := hA.const_mul ((2:ℝ)^K)
    simpa only [Function.comp_def,neg_sub,mul_zero] using h
  apply squeeze_zero' ?_ ?_ hLimit
  · filter_upwards [hPos] with g hg
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hC.le (zpow_nonneg (Nat.cast_nonneg _) _))
      (zpow_nonneg hg.le _))
  · exact moving_chebyshev_scaled_cost_bound c hPos hLog σ C hσ hC K p

private theorem moving_lower_cusp_scaled_cost_bound (n : ℕ → ℕ)
    (hEnvelope : ∀ᶠ g in atTop, (n g+1:ℝ) ≤ sqrt g)
    (c : ℕ → ℝ) (hPos : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (M : ℝ) (hM : 0 < M) (m : ℕ) :
    ∀ᶠ g in atTop, ((n g+1:ℝ)/g)*(1+M/c g^(2*m)) ≤ 2*(g:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨eta,heta,heq⟩ := inverse_scale_power_subpower c hPos hLog M hM (2*m)
  filter_upwards [hPos,hEnvelope,heq,heta.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_ge_atTop (1:ℕ)] with g hcg hEnv hEq hEta hg
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hg₀ : 0 < (g:ℝ) := zero_lt_one.trans_le hg₁
  have hEnv' : (n g+1:ℝ)/g ≤ (g:ℝ)^(-(1/2:ℝ)) := by
    apply (div_le_div_of_nonneg_right hEnv hg₀.le).trans_eq
    calc
      _ = (g:ℝ)^(1/2:ℝ)/(g:ℝ)^(1:ℝ) := by rw [sqrt_eq_rpow,rpow_one]
      _ = _ := by rw [←rpow_sub hg₀]; congr 1; norm_num
  have hEq' : M/c g^(2*m) = (g:ℝ)^(eta g) := by
    simpa only [zpow_neg,zpow_natCast,div_eq_mul_inv] using hEq
  have hM' : 1+M/c g^(2*m) ≤ 2*(g:ℝ)^(1/4:ℝ) := by
    rw [hEq']
    have hp := rpow_le_rpow_of_exponent_le hg₁ hEta.le
    have h1 : 1 ≤ (g:ℝ)^(1/4:ℝ) := one_le_rpow hg₁ (by norm_num)
    linarith
  calc
    _ ≤ ((g:ℝ)^(-(1/2:ℝ)))*(2*(g:ℝ)^(1/4:ℝ)) :=
      mul_le_mul hEnv' hM' (add_nonneg zero_le_one (div_nonneg hM.le (pow_nonneg hcg.le _)))
        (rpow_nonneg hg₀.le _)
    _ = _ := by
      rw [←mul_assoc,mul_comm ((g:ℝ)^(-(1/2:ℝ))) 2,mul_assoc,←rpow_add hg₀]
      congr 2
      norm_num


private theorem moving_lower_cusp_scaled_cost_tendsto (n : ℕ → ℕ)
    (hEnvelope : ∀ᶠ g in atTop, (n g+1:ℝ) ≤ sqrt g)
    (c : ℕ → ℝ) (hPos : ∀ᶠ g in atTop, 0 < c g)
    (hLog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (M : ℝ) (hM : 0 < M) (m : ℕ) :
    Tendsto (fun g => ((n g+1:ℝ)/g)*(1+M/c g^(2*m))) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun g : ℕ => 2*(g:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/4:ℝ))).comp tendsto_natCast_atTop_atTop).const_mul 2
  apply squeeze_zero' ?_ ?_ hLimit
  · filter_upwards [hPos] with g hg
    exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
      (add_nonneg zero_le_one (div_nonneg hM.le (pow_nonneg hg.le _)))
  · exact moving_lower_cusp_scaled_cost_bound n hEnvelope c hPos hLog M hM m

/-- The actual weighted trace admits ONE additive error bound for all
smooth thresholds at least the original moving deficit scale. The test
can vary with the surface type's genus and its threshold. -/
theorem actual_weighted_trace_uniform_eta_error {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (φ : ℝ → ℝ), ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0) →
      (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0) →
      (HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) →
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        (∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop, r g ≤ C*(g:ℝ)^(-ρ)) ∧ ∀ᶠ g in atTop,
        ∀ s ∈ Icc (cuspScale g (n g)) 1,
          Integrable (fun X => totalSmoothTrace A B W S R g (n g) X b d.length (huangPowerDegree σ g)
            (fun x => x*actualMovingTraceXi b φ s x)) (wpProbability G g (n g)) ∧
          |expectedSmoothTrace A B W S R g (n g) b d.length (huangPowerDegree σ g)
            (fun x => x*actualMovingTraceXi b φ s x)-
            ((Nat.choose (n g) 2:ℝ)/(g:ℝ))*(∫ x : AboveOne,x.val*actualMovingTraceXi b φ s x.val ∂V.eta)| ≤ r g := by
  let c (g : ℕ) := cuspScale g (n g)
  have hg : Tendsto (fun g : ℕ => g) atTop atTop := tendsto_id
  have hEnv := critical_cusp_envelope n 0 1 hc (by norm_num)
  have hN : ∀ᶠ g in atTop, 1 ≤ n g := by
    filter_upwards [hPos] with g hp
    by_contra! hn
    have h : n g = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    simp [cuspScale,h] at hp
  obtain ⟨σ,hσ,hσD,hPoly⟩ := NormalSourceMean.critical_actual_polynomial_trace_fixed_data G H A B W D b d 1 (by norm_num)
  refine ⟨σ,hσ,?_⟩
  intro φ hφ hGap hTail
  have hD : 1 ≤ (d.degreeExponent:ℝ) := by exact_mod_cast d.degreeExponent_pos
  have hσ₂ : 2*σ ≤ 1 := by nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hD)]
  obtain ⟨K,hK⟩ := exists_nat_gt (3/σ)
  have hK' : 3 < σ*K := by nlinarith [(div_lt_iff₀ hσ).mp hK]
  let m := 2*V.extension.exponent+2
  obtain ⟨M,C,hM,hC,hApprox⟩ := actual_moving_trace_chebyshev_budget b φ hφ hGap hTail K m
  obtain ⟨M₀,C₀,hM₀,_hC₀,hZero⟩ := actual_moving_trace_chebyshev_budget b φ hφ hGap hTail 0 0
  let Q := huangPowerDegree σ
  let p (g : ℕ) (s : ℝ) := actualChebyshevR (traceMovingMultiplier b) φ s (Q g)
  let ξ (s : ℝ) := actualMovingTraceXi b φ s
  let e (g : ℕ) := C*(Q g:ℝ)^(-(K:ℤ))*c g^(-(2*(K+2*m+2):ℕ):ℤ)
  let dξ (g : ℕ) := 1+M/c g^(2*m)
  let corr (g : ℕ) := (n g:ℝ)/(surfaceArea g (n g)*truncationHeight d.length (Q g))
  let J (s : ℝ) := (∫ x : AboveOne,x.val*ξ s x.val ∂V.eta)
  let Z := M₀+1
  let Ecap (g : ℕ) := criticalPolynomialError d.coefficientBase d.degreeExponent g (n g) (Q g)*Z
  have hQg := huangPowerDegree_tendsto σ hσ
  have hApproxCost := moving_chebyshev_scaled_cost_tendsto c hPos hLog σ C hσ hC K (2*(K+2*m+2)) hK'
  have hEc : ∀ᶠ g in atTop, 0 ≤ e g := by
    filter_upwards [hPos] with g h
    exact mul_nonneg (mul_nonneg hC.le (zpow_nonneg (Nat.cast_nonneg _) _)) (zpow_nonneg h.le _)
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero' hEc ?_ hApproxCost
    filter_upwards [hEc,eventually_ge_atTop (1:ℕ)] with g hEc hg
    have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    exact le_mul_of_one_le_left hEc (by nlinarith)
  have hCuspGenus := sequence_cusps_le_genus (fun g => g) n 1 (by norm_num) hg hEnv
  have hApproxTrace : Tendsto (fun g : ℕ => ((g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2)*e g) atTop (𝓝 0) := by
    have hh := hApproxCost.const_mul 2
    rw [mul_zero] at hh
    apply squeeze_zero' (by filter_upwards [hEc] with g h; positivity) ?_ hh
    filter_upwards [hEc,hCuspGenus,huangPowerDegree_square_bound σ hσ₂,eventually_ge_atTop (1:ℕ)] with g hEc hn hq hg
    have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    have hn' : (n g:ℝ) ≤ g := by exact_mod_cast hn
    have h : (g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2 ≤ 2*(g:ℝ)^2 := by
      nlinarith [mul_le_mul hn' hq (sq_nonneg (Q g:ℝ)) (zero_le_one.trans hg₁)]
    exact (mul_le_mul_of_nonneg_right h hEc).trans_eq (by ring)
  have hCorrectionJet : Tendsto (fun g => ((n g+1:ℝ)^2/(g:ℝ))*e g) atTop (𝓝 0) := by
    apply squeeze_zero' (by filter_upwards [hEc] with g h; positivity) ?_ he
    filter_upwards [hEnv,hEc,eventually_ge_atTop (1:ℕ)] with g hEnv hE hg₁
    have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : (n g+1:ℝ)^2 ≤ (g:ℝ) := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n g+1:ℝ)) (by simpa only [one_mul] using hEnv) 2
      rwa [sq_sqrt hg₀.le] at h
    exact mul_le_of_le_one_left hE ((div_le_one hg₀).mpr hs)
  have hLowCoeff := moving_lower_cusp_scaled_cost_tendsto n
    (hEnv.mono fun _ h => by simpa only [one_mul] using h) c hPos hLog M hM m
  have hCorr := truncation_mass_tendsto_sequence d.length (by linarith [d.length_ge_one])
    (fun g => g) n Q hg hN hQg
  have hOne : ∀ᶠ g in atTop, c g ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [hPos,hc.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with g hp hc₁
    exact ⟨hp,hc₁.le⟩
  have hData : ∀ᶠ g in atTop, ∀ s ∈ Icc (c g) 1, ExceptionalTest (ξ s) ∧
      (Polynomial.X*p g s).natDegree ≤ Q g ∧ HuangPolynomialBound b (p g s) Z ∧
      JetBound m (huangMultiplierA b) (fun x => (p g s).eval x-ξ s x) (e g) ∧
      JetBound m (huangMultiplierA b) (ξ s) (dξ g) ∧ 1 ≤ dξ g := by
    filter_upwards [hOne,hQg.eventually (eventually_ge_atTop 1),he.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with g hc₁ hQ he₁ s hs
    have hs₀ : 0 < s := hc₁.1.trans_le hs.1
    have hs₁ : s ∈ Ioc (0:ℝ) 1 := ⟨hs₀,hs.2⟩
    obtain ⟨hξ,hB,ht⟩ := hApprox s hs₁
    obtain ⟨hDeg,hJ⟩ := ht (Q g) hQ
    obtain ⟨_,hB₀,_⟩ := hZero s hs₁
    have hInv (k : ℕ) : s^(-(k:ℤ)) ≤ (c g)^(-(k:ℤ)) := by
      rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
      exact (inv_le_inv₀ (pow_pos hs₀ _) (pow_pos hc₁.1 _)).2 (pow_le_pow_left₀ hc₁.1.le hs.1 _)
    have hErr : C*(Q g:ℝ)^(-(K:ℤ))*s^(-(2*(K+2*m+2):ℕ):ℤ) ≤ e g :=
      mul_le_mul_of_nonneg_left (hInv _) (mul_nonneg hC.le (zpow_nonneg (Nat.cast_nonneg _) _))
    have hJet : JetBound m (huangMultiplierA b) (fun x => (p g s).eval x-ξ s x) (e g) :=
      ⟨hJ.1.trans hErr,fun j hj x hx => (hJ.2 j hj x hx).trans hErr⟩
    have hNorm : HuangPolynomialBound b (p g s) Z := by
      refine ⟨by dsimp [Z]; linarith,?_⟩
      intro x hx
      have h1 : |(p g s).eval x-ξ s x| ≤ e g := by
        simpa only [iteratedDeriv_zero] using hJet.2 0 (Nat.zero_le _) x hx
      have h2 : |ξ s x| ≤ M₀ := by
        simpa only [Nat.mul_zero,pow_zero,div_one,iteratedDeriv_zero] using hB₀.2 0 le_rfl x hx
      calc
        _ ≤ |(p g s).eval x-ξ s x|+|ξ s x| := by
          simpa only [sub_zero] using abs_sub_le ((p g s).eval x) (ξ s x) 0
        _ ≤ Z := by dsimp only [Z]; linarith
    have hJc : M/s^(2*m) ≤ M/(c g)^(2*m) := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (pow_pos hs₀ _) (pow_pos hc₁.1 _)).2
        (pow_le_pow_left₀ hc₁.1.le hs.1 _)) hM.le
    refine ⟨hξ,hDeg,hNorm,hJet,⟨?_,?_⟩,?_⟩
    · exact add_nonneg zero_le_one (hB.1.trans hJc)
    · intro j hj x hx
      exact (hB.2 j hj x hx).trans (hJc.trans (by dsimp only [dξ]; linarith))
    · exact le_add_of_nonneg_right (hB.1.trans hJc)
  have hEproof := polynomial_error_tendsto_sequence 1 σ d.coefficientBase d.degreeExponent
    (by norm_num) hσD (fun g => g) n Q hg hEnv (Eventually.of_forall (huangPowerDegree_upper σ)) hQg
  have hE0 : Tendsto Ecap atTop (𝓝 0) := by
    simpa only [Ecap,zero_mul] using hEproof.mul_const Z
  obtain ⟨C',hC',hTrace⟩ := expected_moving_trace_eta_budget G H A B W D b S R d V Z (by dsimp [Z]; linarith)
  have hBase := NormalSourceMean.critical_actual_base_orbital_bound G H A B W D b d 1 (by norm_num)
  obtain ⟨g₀,_,hProb⟩ := eventually_all_cusps_probability G
  let r (g : ℕ) := C'*(((g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2)*e g+Ecap g+corr g+
    ((n g+1:ℝ)^2/(g:ℝ))*e g+((n g+1:ℝ)/(g:ℝ))*dξ g)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hCost := ((((hApproxTrace.add hE0).add hCorr).add hCorrectionJet).add hLowCoeff).const_mul C'
    simpa only [r,zero_add,mul_zero] using hCost
  refine ⟨r,hr,?_,?_⟩
  · let ρ := min (σ*K-3) (min (1/2-3*σ*d.degreeExponent) (min σ (1/4)))
    have hρ : 0 < ρ := lt_min (sub_pos.mpr hK')
      (lt_min (sub_pos.mpr hσD) (lt_min hσ (by norm_num)))
    let Cpoly : ℝ := 2*(3*d.coefficientBase:ℝ)^(3*d.degreeExponent)
    let Cap : ℝ := C'*(3*(2:ℝ)^K+(Cpoly+2)*Z+4)
    have hCpoly : 0 ≤ Cpoly := by dsimp only [Cpoly]; positivity
    have hZ : 0 < Z := by dsimp only [Z]; linarith
    refine ⟨ρ,Cap,hρ,by dsimp only [Cap]; positivity,?_⟩
    have hA := moving_chebyshev_scaled_cost_bound c hPos hLog σ C hσ hC K (2*(K+2*m+2))
    have hL := moving_lower_cusp_scaled_cost_bound n
      (hEnv.mono fun _ h => by simpa only [one_mul] using h) c hPos hLog M hM m
    filter_upwards [hA,hL,hEc,hEnv,hN,hCuspGenus,huangPowerDegree_square_bound σ hσ₂,
      huangPowerDegree_lower σ hσ,eventually_ge_atTop (3:ℕ)] with g hA hL hE hEnv hn hnG hQsq hQlo hg
    have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
    have hg₀ := zero_lt_one.trans_le hg₁
    have hQ₀ : 0 < (Q g:ℝ) := (div_pos (rpow_pos_of_pos hg₀ _) (by norm_num)).trans_le hQlo
    have hPow (x : ℝ) (hx : ρ ≤ x) : (g:ℝ)^(-x) ≤ (g:ℝ)^(-ρ) :=
      rpow_le_rpow_of_exponent_le hg₁ (neg_le_neg hx)
    have hP1 : (g:ℝ)^(3-σ*K) ≤ (g:ℝ)^(-ρ) := by
      rw [show 3-σ*K= -(σ*K-3) by ring]
      exact hPow _ (min_le_left _ _)
    have hP2 : (g:ℝ)^(3*σ*d.degreeExponent-1/2) ≤ (g:ℝ)^(-ρ) := by
      rw [show 3*σ*d.degreeExponent-1/2= -(1/2-3*σ*d.degreeExponent) by ring]
      exact hPow _ ((min_le_right _ _).trans (min_le_left _ _))
    have hP3 : (g:ℝ)^(-σ) ≤ (g:ℝ)^(-ρ) :=
      hPow _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hP4 : (g:ℝ)^(-(1/4:ℝ)) ≤ (g:ℝ)^(-ρ) :=
      hPow _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hA' : (g:ℝ)^2*e g ≤ ((2:ℝ)^K)*(g:ℝ)^(-ρ) :=
      hA.trans (mul_le_mul_of_nonneg_left hP1 (by positivity))
    have hInv : (Q g:ℝ)⁻¹ ≤ 2*(g:ℝ)^(-ρ) := by
      calc
        _ ≤ ((g:ℝ)^σ/2)⁻¹ := (inv_le_inv₀ hQ₀ (by positivity)).2 hQlo
        _ = 2*(g:ℝ)^(-σ) := by rw [rpow_neg hg₀.le,inv_div,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hP3 (by norm_num)
    have hHalf : (1/2:ℝ)^(Q g) ≤ 2*(g:ℝ)^(-ρ) := by
      have hTwoNat (q : ℕ) : q+1 ≤ 2^q := by
        induction q with
        | zero => norm_num
        | succ q hq => rw [pow_succ]; omega
      have hTwo : (Q g:ℝ) ≤ (2:ℝ)^(Q g) := by
        exact_mod_cast (Nat.le_succ (Q g)).trans (hTwoNat (Q g))
      rw [one_div,inv_pow]
      exact ((inv_le_inv₀ (by positivity : 0 < (2:ℝ)^(Q g)) hQ₀).2 hTwo).trans hInv
    have hEcap : Ecap g ≤ (Cpoly+2)*Z*(g:ℝ)^(-ρ) := by
      have hh := critical_polynomial_error_bound 1 σ d.coefficientBase d.degreeExponent g (n g) (Q g)
        (by norm_num) (by omega) hEnv (huangPowerDegree_upper σ g)
      have hcap : criticalPolynomialError d.coefficientBase d.degreeExponent g (n g) (Q g) ≤
          (Cpoly+2)*(g:ℝ)^(-ρ) := by
        calc
          _ ≤ Cpoly*(g:ℝ)^(3*σ*d.degreeExponent-1/2)+(1/2:ℝ)^(Q g) := by
            simpa only [Cpoly,one_pow,mul_one,one_mul] using hh
          _ ≤ Cpoly*(g:ℝ)^(-ρ)+2*(g:ℝ)^(-ρ) :=
            add_le_add (mul_le_mul_of_nonneg_left hP2 hCpoly) hHalf
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hcap hZ.le).trans_eq (by ring)
    have hArea := area_ge_cusps g (n g) hg hn
    have hArea0 := surfaceArea_pos g (n g) hg
    have hTrunc : (Q g:ℝ) ≤ truncationHeight d.length (Q g) := by
      unfold truncationHeight
      have h1 := mul_le_mul_of_nonneg_right d.length_ge_one hQ₀.le
      have h2 := Real.add_one_le_exp (d.length*(Q g:ℝ))
      have h3 := Real.exp_pos (d.length*(Q g:ℝ))
      linarith only [h1,h2,h3]
    have hCor : corr g ≤ 2*(g:ℝ)^(-ρ) := by
      calc
        _ = ((n g:ℝ)/surfaceArea g (n g))/truncationHeight d.length (Q g) := (div_div _ _ _).symm
        _ ≤ 1/truncationHeight d.length (Q g) :=
          div_le_div_of_nonneg_right ((div_le_one hArea0).mpr hArea) (hQ₀.le.trans hTrunc)
        _ ≤ (Q g:ℝ)⁻¹ := by rw [one_div]; exact (inv_le_inv₀ (hQ₀.trans_le hTrunc) hQ₀).2 hTrunc
        _ ≤ _ := hInv
    have hTrace : ((g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2)*e g ≤ 2*((2:ℝ)^K)*(g:ℝ)^(-ρ) := by
      have hnG' : (n g:ℝ) ≤ g := by exact_mod_cast hnG
      have hh : (g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2 ≤ 2*(g:ℝ)^2 := by
        nlinarith [mul_le_mul hnG' hQsq (sq_nonneg (Q g:ℝ)) (zero_le_one.trans hg₁)]
      calc
        _ ≤ (2*(g:ℝ)^2)*e g := mul_le_mul_of_nonneg_right hh hE
        _ = 2*((g:ℝ)^2*e g) := by ring
        _ ≤ 2*(((2:ℝ)^K)*(g:ℝ)^(-ρ)) := mul_le_mul_of_nonneg_left hA' (by norm_num)
        _ = _ := by ring
    have hJet : ((n g+1:ℝ)^2/(g:ℝ))*e g ≤ ((2:ℝ)^K)*(g:ℝ)^(-ρ) := by
      have hsq : (n g+1:ℝ)^2 ≤ g := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n g+1:ℝ))
          (by simpa only [one_mul] using hEnv) 2
        rwa [sq_sqrt hg₀.le] at h
      calc
        _ ≤ e g := mul_le_of_le_one_left hE ((div_le_one hg₀).mpr hsq)
        _ ≤ (g:ℝ)^2*e g := le_mul_of_one_le_left hE (by nlinarith only [hg₁])
        _ ≤ _ := hA'
    have hLow : ((n g+1:ℝ)/(g:ℝ))*dξ g ≤ 2*(g:ℝ)^(-ρ) :=
      hL.trans (mul_le_mul_of_nonneg_left hP4 (by norm_num))
    calc
      r g ≤ C'*(2*((2:ℝ)^K)*(g:ℝ)^(-ρ)+(Cpoly+2)*Z*(g:ℝ)^(-ρ)+2*(g:ℝ)^(-ρ)+
          ((2:ℝ)^K)*(g:ℝ)^(-ρ)+2*(g:ℝ)^(-ρ)) := by
        dsimp only [r]
        gcongr
      _ = _ := by dsimp only [Cap]; ring
  · filter_upwards [hData,hEc,hN,hEnv,hBase,hQg.eventually (eventually_ge_atTop 2),hPoly,
      eventually_ge_atTop (max g₀ 3)] with g hData hEco hn hEnv hBase hQ hPoly hg s hs
    obtain ⟨hξ,hDeg,hNorm,hJ,hBJ,hB⟩ := hData s hs
    have hg₃ := (le_max_right g₀ 3).trans hg
    have hstable : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hSup (x : ℝ) (hx : x ∈ Icc 0 (huangMultiplierA b)) : |(p g s).eval x-ξ s x| ≤ e g := by
      simpa only [iteratedDeriv_zero] using hJ.2 0 (Nat.zero_le _) x hx
    have h := hTrace g (n g) (Q g) hg₃ hn ((by decide : (1:ℕ) ≤ 2).trans hQ) (hProb g ((le_max_left g₀ 3).trans hg) (n g))
      (ξ s) hξ (p g s) (e g) (e g) (dξ g) hEco hEco hB hDeg hNorm hSup hJ hBJ (hBase (n g) hEnv)
    have hE := hPoly (n g) (Q g) (p g s) Z hn hQ (huangPowerDegree_upper σ g) hEnv hDeg hNorm
    refine ⟨?_,?_⟩
    · simpa only [totalSmoothTrace,dite_eq_left hstable] using h.1
    · have hAll : C'*(((g:ℝ)+(n g:ℝ)*(Q g:ℝ)^2)*e g+
          huangPolynomialRemainder G H A b g (n g) (Q g) (p g s) d.length+corr g+
          ((n g+1:ℝ)^2/(g:ℝ))*e g+((n g+1:ℝ)/(g:ℝ))*dξ g) ≤ r g := by
        dsimp only [r,Ecap]
        gcongr
      simpa only [expectedSmoothTrace,totalSmoothTrace,dite_eq_left hstable,J,ξ] using h.2.trans hAll

/-- The fixed moving test of (K.3)–(K.4) follows by setting the smaller
parameter at the original cusp scale in the uniform weighted estimate. -/
theorem actual_weighted_moving_trace_asymptotic_eta {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (φ : ℝ → ℝ), ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0) →
      (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0) →
      (HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) →
      (∀ᶠ g in atTop, Integrable
        (fun X => totalSmoothTrace A B W S R g (n g) X b d.length (huangPowerDegree σ g)
          (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)) (wpProbability G g (n g))) ∧
      Tendsto (fun g => expectedSmoothTrace A B W S R g (n g) b d.length (huangPowerDegree σ g)
          (fun x => x*actualMovingTraceXi b φ (cuspScale g (n g)) x)-
          ((Nat.choose (n g) 2:ℝ)/(g:ℝ))*(∫ x : AboveOne,x.val*actualMovingTraceXi b φ (cuspScale g (n g)) x.val ∂V.eta))
      atTop (𝓝 0) := by
  obtain ⟨σ,hσ,h⟩ := actual_weighted_trace_uniform_eta_error G H A B W D S R b d V n hc hPos hLog
  refine ⟨σ,hσ,?_⟩
  intro φ hφ hGap hTail
  obtain ⟨r,hr,_,hBound⟩ := h φ hφ hGap hTail
  have hTest := hc.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hNow := (hBound.and hTest).mono (fun g hg => hg.1 _ ⟨le_rfl,hg.2.le⟩)
  refine ⟨hNow.mono (fun _ hg => hg.1),?_⟩
  apply squeeze_zero_norm' _ hr
  exact hNow.mono (fun _ hg => by simpa only [norm_eq_abs] using hg.2)

end WP.V5.Spectral.ActualMeanCorrection
