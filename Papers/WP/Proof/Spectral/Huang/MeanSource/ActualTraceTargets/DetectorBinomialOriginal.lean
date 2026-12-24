import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialDegree
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorTargets
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Coordinate
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm

/-! The literal polynomial and scalar budgets of J.12 and (J.26).
Every constant uses the original fixed bump and threshold. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceReview

open Set Real Polynomial WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.DetectorProof

theorem detectorBeta_range (b : HuangBump) (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1/4) :
    detectorBeta b ε ∈ Set.Ioo 1 (huangMultiplierA b) := by
  let ell := 1/4-ε
  have hl : 0 < ell := sub_pos.mpr hεq
  have hql : ell < 1/4 := sub_lt_self _ hε
  have hA := multiplier_strictAntiOn b
  have hLow := hA (show ell ∈ Set.Iic (1/4) from hql.le)
    (Set.mem_Iic.mpr (le_rfl : (1/4:ℝ) ≤ 1/4)) hql
  have hHigh := hA (show (0:ℝ) ∈ Set.Iic (1/4) by norm_num)
    (show ell ∈ Set.Iic (1/4) from hql.le) hl
  exact ⟨by simpa only [multiplier_quarter,ell,detectorBeta] using hLow,
    by simpa only [multiplier_zero,ell,detectorBeta] using hHigh⟩

/-- The exact original detector quotient has the two norm estimates, with
the printed exponential rate in the real-axis and exceptional windows. -/
theorem actual_binomial_detector_scalars : binomialScalarTarget := by
  intro b ε hε hεq
  dsimp only
  let a := huangMultiplierA b
  let β := detectorBeta b ε
  let θ := detectorTheta b ε
  let d := detectorGap b ε
  let κ := detectorKappa b ε
  let C₀ := 2/(a*θ)
  have hBeta : β ∈ Set.Ioo 1 a := detectorBeta_range b ε hε hεq
  have ha : 1 < a := hBeta.1.trans hBeta.2
  have hA : 0 < a := zero_lt_one.trans ha
  have ht : θ ∈ Set.Ioo 0 1 := by
    change 0 < (1+β)/(2*a) ∧ (1+β)/(2*a) < 1
    exact ⟨div_pos (by linarith [hBeta.1]) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [hBeta.2])⟩
  have hd : 0 < d := div_pos (sub_pos.mpr hBeta.1) (by positivity)
  have hκ : κ = d^2/4 := rfl
  have hκPos : 0 < κ := by rw [hκ]; positivity
  have hCpos : 0 < C₀ := div_pos (by norm_num) (mul_pos hA ht.1)
  have hCge : (a*θ)⁻¹ ≤ C₀ := by
    unfold C₀
    rw [←one_div]
    exact (div_le_div_iff_of_pos_right (mul_pos hA ht.1)).mpr (by norm_num)
  have hLeft : θ-d = 1/a := by
    change (1+β)/(2*a)-(β-1)/(2*a) = _
    ring
  have hRight : θ+d = β/a := by
    change (1+β)/(2*a)+(β-1)/(2*a) = _
    ring
  refine ⟨hBeta.1,hBeta.2,ht.1,ht.2,hκPos,hCpos,?_⟩
  intro Q hQ
  change max 2 ⌈1+2*(1-θ)/d⌉₊ ≤ Q at hQ
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1 ≤ Q := by omega
  have hWindowR : 1+2*(1-θ)/d ≤ (Q:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hQ)
  have hWindow : 2*(1-θ) ≤ d*((Q:ℝ)-1) := by
    have h := (div_le_iff₀ hd).mp (show 2*(1-θ)/d ≤ (Q:ℝ)-1 by linarith [hWindowR])
    simpa only [mul_comm] using h
  obtain ⟨hk,hkQ⟩ := detectorIndex_bounds θ ht Q hQ1
  change 1 ≤ detectorIndex θ Q ∧
    (Polynomial.X * detectorQuotient a θ Q).natDegree ≤ Q ∧
    HuangPolynomialBound b (detectorQuotient a θ Q) C₀ ∧
    realPolynomialNorm (detectorQuotient a θ Q) ≤ C₀*exp (-κ*(Q:ℝ)) ∧
    (detectorPolynomial a θ Q).eval a=1 ∧
    (∀ x∈Set.Icc 0 a, 0≤(detectorPolynomial a θ Q).eval x ∧
      (detectorPolynomial a θ Q).eval x≤1) ∧
    ∀ x∈Set.Icc β a, 1-exp (-8*κ*(Q:ℝ))≤(detectorPolynomial a θ Q).eval x
  refine ⟨hk,?_,⟨hCpos.le,?_⟩,?_,detectorPolynomial_eval_endpoint a θ hA Q hkQ,
    fun _ hx => detectorPolynomial_bounds a θ hA Q hx,?_⟩
  · rw [X_mul_detectorQuotient a θ Q hk]
    exact detectorPolynomial_natDegree_le a θ Q
  · intro x hx
    exact (detectorQuotient_uniform_bound a θ hA ht Q hQ1 x hx).trans hCge
  · unfold realPolynomialNorm
    apply csSup_le
    · exact ⟨|(detectorQuotient a θ Q).eval 0|,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩⟩
    · rintro r ⟨x,hx,rfl⟩
      have h := detectorQuotient_small_axis_bound a θ d ha ht hd hLeft.ge Q hQ2 hWindow x hx
      rw [← hκ] at h
      exact h.trans (mul_le_mul_of_nonneg_right hCge (exp_pos _).le)
  · intro x hx
    have hxA : x ∈ Set.Icc 0 a := ⟨(zero_le_one.trans hBeta.1.le).trans hx.1,hx.2⟩
    have hθ : θ+d ≤ x/a := by
      rw [hRight]
      exact (div_le_div_iff_of_pos_right hA).mpr hx.1
    have h := detectorPolynomial_above_threshold a θ d hA hd.le Q hkQ x hxA hθ
    rwa [show -2*(Q:ℝ)*d^2 = -8*κ*(Q:ℝ) by rw [hκ]; ring] at h

private theorem exp_le_half_of_ceiling (rate : ℝ) (hRate : 0 < rate) (Q : ℕ)
    (hQ : ⌈log 2/rate⌉₊ ≤ Q) : exp (-rate*(Q:ℝ)) ≤ 1/2 := by
  have h := (div_le_iff₀ hRate).mp (Nat.ceil_le.mp hQ)
  calc
    _ ≤ exp (-log 2) := exp_le_exp.mpr (by linarith only [h])
    _ = _ := by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]

/-- The scalar part of J.12, including the original degree at every positive
integer Q and the exact pair of half-loss bounds above the printed threshold. -/
theorem actual_j12_detector_scalar_family (b : HuangBump) (ε L : ℝ)
    (hε : 0 < ε) (hεq : ε < 1/4) (hL : 1 ≤ L) :
    let a := huangMultiplierA b
    let β := detectorBeta b ε
    let θ := detectorTheta b ε
    let κ := detectorKappa b ε
    let C₀ := 2/(a*θ)
    1 < β ∧ β < a ∧ 0 < κ ∧ 0 < C₀ ∧
    ∀ (Q : ℕ), 1 ≤ Q →
      let p := detectorPolynomial a θ Q
      let q := detectorQuotient a θ Q
      p.natDegree = Q ∧ p.eval 0 = 0 ∧ p.eval a = 1 ∧
      Polynomial.X*q = p ∧ (∀ x∈Set.Icc 0 a, 0 ≤ p.eval x ∧ p.eval x ≤ 1) ∧
      (detectorDegreeThreshold b L ε ≤ Q →
        huangPolynomialNorm b q ≤ C₀ ∧
        realPolynomialNorm q ≤ C₀*exp (-κ*(Q:ℝ)) ∧
        (∀ x∈Set.Icc β a,1-exp (-8*κ*(Q:ℝ)) ≤ p.eval x) ∧
        exp (-8*κ*(Q:ℝ)) ≤ 1/2 ∧ exp (-(2*sqrt ε*L)*(Q:ℝ)) ≤ 1/2) := by
  dsimp only
  let a := huangMultiplierA b
  let β := detectorBeta b ε
  let θ := detectorTheta b ε
  let κ := detectorKappa b ε
  let C₀ := 2/(a*θ)
  obtain ⟨hβ,hβa,hθ0,hθ1,hκ,hC,hScalar⟩ :=
    actual_binomial_detector_scalars b ε hε hεq
  have hA : 0 < a := zero_lt_one.trans (hβ.trans hβa)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨hβ,hβa,hκ,hC,?_⟩
  intro Q hQ
  obtain ⟨hk,hkQ⟩ := detectorIndex_bounds θ ⟨hθ0,hθ1⟩ Q hQ
  have hz : (detectorPolynomial a θ Q).eval 0 = 0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using detectorPolynomial_coeff_zero a θ Q hk
  refine ⟨detectorPolynomial_natDegree_eq a θ hA Q hk hkQ,hz,
    detectorPolynomial_eval_endpoint a θ hA Q hkQ,X_mul_detectorQuotient a θ Q hk,
    fun _ hx => detectorPolynomial_bounds a θ hA Q hx,?_⟩
  intro hFull
  change max (detectorWindowDegree b ε)
    (max ⌈log 2/(8*κ)⌉₊ ⌈log 2/(2*sqrt ε*L)⌉₊) ≤ Q at hFull
  have hWindow : detectorWindowDegree b ε ≤ Q := (le_max_left _ _).trans hFull
  have hC1 : ⌈log 2/(8*κ)⌉₊ ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hFull)
  have hC2 : ⌈log 2/(2*sqrt ε*L)⌉₊ ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hFull)
  obtain ⟨_,_,hNorm,hReal,_,_,hTail⟩ := hScalar Q hWindow
  refine ⟨huangPolynomialNorm_le b _ C₀ hA.le hNorm,hReal,hTail,?_,?_⟩
  · simpa only [neg_mul] using exp_le_half_of_ceiling (8*κ) (by positivity) Q hC1
  · exact exp_le_half_of_ceiling (2*sqrt ε*L) (by positivity) Q hC2

end WP.V5.Spectral.ActualTraceReview
