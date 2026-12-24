import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Smooth
import Papers.WP.Proof.Spectral.Huang.Sublinear.FirstMoment
import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualPolynomial

/-! The normalized compressed smooth trace in Appendix V.
All traces use the original source and its polynomial cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
  CriticalMeanSource DetectorProof Real Filter MeasureTheory Polynomial
open scoped _root_.Topology

private theorem sublinear_approximation_power_cost
    {b : HuangBump} {m : ℕ} {ξ : ℝ → ℝ} (a : SmoothPolynomialApproximation b m ξ)
    (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun τ : ℝ => τ ^ 2 * a.error ⌊τ ^ σ⌋₊) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / σ)
  have hkσ : 2 < σ * k := by
    have h := (div_lt_iff₀ hσ).mp hk
    nlinarith
  obtain ⟨C, hC, hrapid⟩ := a.rapid k
  have hpower : Tendsto (fun τ : ℝ => τ ^ (2 - σ * k)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (show 0 < σ * k - 2 by linarith) using 1
    funext τ
    congr 1
    ring
  apply squeeze_zero' (Eventually.of_forall fun τ => mul_nonneg (sq_nonneg _) (a.error_nonneg _)) _
    (show Tendsto (fun τ : ℝ => (C * 2 ^ k) * τ ^ (2 - σ * k)) atTop (𝓝 0) by
      simpa only [mul_zero] using hpower.const_mul (C * 2 ^ k))
  filter_upwards [eventually_gt_atTop (0 : ℝ), sublinear_power_degree_envelope σ hσ,
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (2 : ℝ))] with τ hτ hQ hlarge
  have hfloor : τ ^ σ / 2 ≤ (⌊τ ^ σ⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (τ ^ σ)
    linarith
  calc
    _ ≤ τ ^ 2 * (C / (⌊τ ^ σ⌋₊ : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (hrapid _ (by omega : 0 < ⌊τ ^ σ⌋₊)) (sq_nonneg _)
    _ ≤ τ ^ 2 * (C / (τ ^ σ / 2) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      gcongr
    _ = _ := by
      rw [div_pow, ← rpow_mul_natCast hτ.le, rpow_sub hτ]
      field_simp [(rpow_pos_of_pos hτ (σ * k)).ne']
      norm_num [Real.rpow_two]

/-- The source normalization D=(n+1)^2/g gives a quadratic-in-cusps
coefficient pairing without imposing any critical-density envelope. -/
theorem sublinear_source_correction_eta_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (p : ℕ → Polynomial ℝ) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i, JetBound (2 * V.extension.exponent + 2) (huangMultiplierA b)
      (fun x => (p i).eval x - ξ x) (e i)) :
    Tendsto (fun i => firstCorrection G H A (n i)
      (huangPolynomialTest b (Polynomial.X * p i)) / (n i + 1 : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 * ∫ x : AboveOne, x.val * ξ x.val ∂V.eta)) := by
  have h1 := ActualMeanCorrection.actual_polynomial_functional_tendsto V.extension 1 (by omega) p ξ hξ.1 e he hj
  have h2 := ActualMeanCorrection.actual_polynomial_functional_tendsto V.extension 2 (by omega) p ξ hξ.1 e he hj
  have h3 := ActualMeanCorrection.actual_polynomial_functional_tendsto V.extension 3 (by omega) p ξ hξ.1 e he hj
  have hdict (j : ℕ) (hj : 1 ≤ j) (p : Polynomial ℝ) :
      firstCorrection G H A j (huangPolynomialTest b (Polynomial.X*p)) =
        V.extension.functional j (fun x => p.eval x) := (V.extension.polynomial j hj p).symm
  have h0' : Tendsto (fun i => correctionW0 G H A
      (huangPolynomialTest b (Polynomial.X * p i))) atTop
      (𝓝 (3 * V.extension.functional 1 ξ - 3 * V.extension.functional 2 ξ + V.extension.functional 3 ξ)) := by
    simp only [correctionW0, hdict 1 (by omega), hdict 2 (by omega), hdict 3 (by omega)]
    exact ((h1.const_mul 3).sub (h2.const_mul 3)).add h3
  have h1' : Tendsto (fun i => correctionW1 G H A
      (huangPolynomialTest b (Polynomial.X * p i))) atTop
      (𝓝 (3 * V.extension.functional 2 ξ - 2 * V.extension.functional 1 ξ - V.extension.functional 3 ξ)) := by
    simp only [correctionW1, hdict 1 (by omega), hdict 2 (by omega), hdict 3 (by omega)]
    exact ((h2.const_mul 3).sub (h1.const_mul 2)).sub h3
  have h2' : Tendsto (fun i => correctionW2 G H A
      (huangPolynomialTest b (Polynomial.X * p i))) atTop
      (𝓝 (∫ x : AboveOne, x.val * ξ x.val ∂V.eta)) := by
    simp only [correctionW2, hdict 1 (by omega), hdict 2 (by omega), hdict 3 (by omega)]
    rw [← (V.weighted ξ hξ).2]
    exact (h3.sub (h2.const_mul 2)).add h1
  have hn' : Tendsto (fun i => (n i + 1 : ℝ)) atTop atTop := by
    have hcast : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hcast.eventually (eventually_ge_atTop B)] with i hi
    linarith
  have hi : Tendsto (fun i => (n i + 1 : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn'
  have hr : Tendsto (fun i => 1 - (n i + 1 : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using hi.const_sub 1
  have hchoose : Tendsto (fun i => (1 - (n i + 1 : ℝ)⁻¹) *
      (1 - 2 * (n i + 1 : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [mul_zero, sub_zero, one_mul] using (hr.mul ((hi.const_mul 2).const_sub 1)).div_const 2
  have h := (((hi.pow 2).mul h0').add ((hr.mul hi).mul h1')).add (hchoose.mul h2')
  obtain ⟨L,T,_hL,_hT,_ha,ht⟩ := actual_bump_tests b
  convert h using 1
  · funext i
    rw [show firstCorrection G H A (n i) (huangPolynomialTest b (Polynomial.X * p i)) =
        correctionW0 G H A (huangPolynomialTest b (Polynomial.X * p i)) +
        (n i : ℝ) * correctionW1 G H A (huangPolynomialTest b (Polynomial.X * p i)) +
        (Nat.choose (n i) 2 : ℝ) * correctionW2 G H A (huangPolynomialTest b (Polynomial.X * p i)) by
      simpa only [polynomialTestInSpace_coe] using
        ActualMeanCorrection.actual_source_first_correction_quadratic G H A B W D (n i)
          (polynomialTestInSpace b L T ht (Polynomial.X * p i)), Nat.cast_choose_two]
    field_simp [show (n i + 1 : ℝ) ≠ 0 by positivity]
    ring
  · simp

/-- The actual compressed smooth trace, with its constant projection
removed, converges on the sublinear scale to the canonical quadratic
coefficient measure. This includes smooth multiplier tests nonzero at
the spectral endpoint λ = 0. -/
theorem sublinear_smooth_mean_with_approximation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hτ : Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (a : SmoothPolynomialApproximation b (2*V.extension.exponent+2) ξ) :
    ∃ σ : ℝ, 0 < σ ∧
      let Q : ℕ → ℕ := fun i => ⌊((g i : ℝ) / (n i + 1 : ℝ)) ^ σ⌋₊
      (∀ᶠ i : ℕ in atTop, Integrable
        (fun X => totalSmoothTrace A B W S R (g i) (n i) X b d.length (Q i)
          (fun x => x * ξ x)) (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i => expectedSmoothTrace A B W S R (g i) (n i) b d.length
        (Q i) (fun x => x * ξ x) / ((n i + 1 : ℝ) ^ 2 / (g i : ℝ))) atTop
        (𝓝 (1 / 2 * ∫ x : AboveOne, x.val * ξ x.val ∂V.eta)) := by
  let τ : ℕ → ℝ := fun i => (g i : ℝ) / (n i + 1 : ℝ)
  let scale : ℕ → ℝ := fun i => (n i + 1 : ℝ) ^ 2 / (g i : ℝ)
  obtain ⟨s,hσ,hsSmall,n₀,hn₀,hpoly⟩ := sublinear_actual_polynomial_trace_fixed_data G H A B W D b d
  let σ := min s (1/2)
  have hσ' : 0 < σ := lt_min hσ (by norm_num)
  have hσ2 : 2 * σ ≤ 1 := by have := min_le_right s (1/2 : ℝ); dsimp [σ]; linarith
  have hs' : 3 * σ * d.degreeExponent < 1 := by
    have hle : σ ≤ s := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (Nat.cast_nonneg _)).trans_lt hsSmall
  let Q : ℕ → ℕ := fun i => ⌊τ i ^ σ⌋₊
  let p : ℕ → Polynomial ℝ := fun i => a.polynomial (Q i)
  let E : ℕ → ℝ := fun i => huangPolynomialRemainder G H A b (g i) (n i) (Q i) (p i) d.length
  let corr : ℕ → ℝ := fun i => (n i : ℝ) / (surfaceArea (g i) (n i) * truncationHeight d.length (Q i))
  let err : ℕ → ℝ := fun i => ((g i : ℝ) + (n i : ℝ) * (Q i : ℝ)^2) * a.error (Q i)
  have hQgrows : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [((tendsto_rpow_atTop hσ').comp hτ).eventually
      (eventually_ge_atTop (N : ℝ))] with i hi
    exact Nat.le_floor hi
  have hQ₂ : ∀ᶠ i in atTop, 2 ≤ Q i ∧ (Q i : ℝ) ≤ τ i ^ σ :=
    hτ.eventually (sublinear_power_degree_envelope σ hσ')
  have hτ₁ : ∀ᶠ i in atTop, 1 ≤ τ i := hτ.eventually (eventually_ge_atTop 1)
  have hgen : ∀ᶠ i in atTop, 3 ≤ g i := hg.eventually (eventually_ge_atTop 3)
  have hn₁ : ∀ᶠ i in atTop, 1 ≤ n i := hn.eventually (eventually_ge_atTop 1)
  have hpos : ∀ᶠ i in atTop, 0 < scale i := hgen.mono fun i hi => by
    have : 0 < (g i : ℝ) := by exact_mod_cast (show 0 < g i by omega)
    dsimp [scale]
    positivity
  have hratio (i : ℕ) (hi : 3 ≤ g i) : τ i * (n i + 1 : ℝ) = (g i : ℝ) := by
    dsimp [τ]
    exact div_mul_cancel₀ _ (by positivity)
  have hEbound : ∀ᶠ i in atTop, E i / scale i ≤
      a.normBound * (2 * ((((3 * d.coefficientBase * Q i : ℕ) : ℝ) ^ d.degreeExponent) ^ 3) / τ i +
        (1 / 2 : ℝ) ^ Q i) := by
    filter_upwards [hτ.eventually hpoly, hn.eventually (eventually_ge_atTop n₀), hQ₂, hτ₁, hgen, hpos]
      with i hp hni hQi ht hgi hsc
    have hdeg : (Q i : ℝ) ≤ τ i ^ s :=
      hQi.2.trans (rpow_le_rpow_of_exponent_le ht (min_le_left _ _))
    have hnonneg : 0 ≤ huangMultiplierA b := by linarith [d.multiplier_gt_one]
    have hnorm := huangPolynomialNorm_le b (p i) a.normBound hnonneg (a.norm (Q i))
    have hi := hp (g i) (n i) (Q i) (p i) rfl hni hQi.1 hdeg (a.degree (Q i) (by omega))
    have hg0 : (0 : ℝ) < g i := by exact_mod_cast (show 0 < g i by omega)
    have hs0 : (0 : ℝ) < n i + 1 := by positivity
    apply (div_le_iff₀ hsc).mpr
    calc
      E i ≤ _ := hi
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by
        dsimp only [τ, scale]
        field_simp [hg0.ne', hs0.ne']
  have hE : Tendsto (fun i => E i / scale i) atTop (𝓝 0) := by
    apply squeeze_zero' (hpos.mono fun i hi => div_nonneg (abs_nonneg _) hi.le) hEbound
    simpa only [mul_zero] using
      (sublinear_polynomial_relative_error_tendsto τ Q d.coefficientBase d.degreeExponent σ hs'
        hτ hQgrows (hQ₂.mono fun _ h => h.2)).const_mul a.normBound
  have hε : Tendsto (fun i => err i / scale i) atTop (𝓝 0) := by
    apply squeeze_zero' (hpos.mono fun i hi => by
      dsimp only [err]
      exact div_nonneg (mul_nonneg (by positivity) (a.error_nonneg _)) hi.le) _
      (show Tendsto (fun i => 2 * (τ i ^ 2 * a.error (Q i))) atTop (𝓝 0) by
        simpa only [mul_zero, Function.comp_def, τ, Q] using ((sublinear_approximation_power_cost a σ hσ').comp hτ).const_mul 2)
    filter_upwards [hgen,hpos,hτ₁,hQ₂] with i hgi hsc ht hQi
    have hsq : (Q i : ℝ)^2 ≤ τ i := calc
      _ ≤ (τ i ^ σ)^2 := by gcongr; exact hQi.2
      _ = τ i ^ (σ * 2) := (rpow_mul_natCast (by linarith) _ 2).symm
      _ ≤ τ i ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le ht (by linarith)
      _ = _ := rpow_one _
    have hh := mul_le_mul hsq (show (n i : ℝ) ≤ (n i + 1 : ℝ) by linarith)
      (Nat.cast_nonneg _) (show (0 : ℝ) ≤ τ i by linarith)
    have hbulk : (g i : ℝ) + (n i : ℝ) * (Q i : ℝ)^2 ≤ 2 * (g i : ℝ) := by
      nlinarith only [hh, hratio i hgi]
    have hg0 : (0 : ℝ) < g i := by exact_mod_cast (show 0 < g i by omega)
    have hs0 : (0 : ℝ) < n i + 1 := by positivity
    calc
      _ ≤ (2 * (g i : ℝ)) * a.error (Q i) / scale i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbulk (a.error_nonneg _)) hsc.le
      _ = _ := by dsimp only [scale, τ]; field_simp [hg0.ne', hs0.ne']
  have hQcast : Tendsto (fun i => (Q i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hQgrows
  have hL : 0 < d.length := by linarith [d.length_ge_one]
  have hY : Tendsto (fun i => truncationHeight d.length (Q i)) atTop atTop := by
    simpa only [truncationHeight, Function.comp_def] using
      (tendsto_exp_atTop.comp (hQcast.const_mul_atTop hL)).const_mul_atTop (show 0 < (3 : ℝ) by norm_num)
  have hcorr : Tendsto (fun i => corr i / scale i) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hY : Tendsto
      (fun i => (truncationHeight d.length (Q i))⁻¹) atTop (𝓝 0))
    · filter_upwards [hgen,hpos] with i hi hs
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (surfaceArea_pos _ _ hi).le
        (by unfold truncationHeight; positivity))) hs.le
    · filter_upwards [hgen,hpos] with i hi hs
      have hg0 : (0 : ℝ) < g i := by exact_mod_cast (show 0 < g i by omega)
      have hg3 : (3 : ℝ) ≤ g i := by exact_mod_cast hi
      have hn0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
      have hr : (g i : ℝ) ≤ surfaceArea (g i) (n i) := by
        unfold surfaceArea
        calc
          _ ≤ 2 * Real.pi * (g i : ℝ) :=
            le_mul_of_one_le_left hg0.le (by linarith [Real.pi_gt_three])
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hT : 0 < truncationHeight d.length (Q i) := by unfold truncationHeight; positivity
      have hscale := mul_le_mul (show (n i : ℝ) ≤ (n i + 1 : ℝ)^2 by
        nlinarith [sq_nonneg (n i : ℝ)]) hr hg0.le (sq_nonneg _)
      dsimp only [corr, scale, Function.comp_apply]
      apply (div_le_iff₀ hs).mpr
      apply (div_le_iff₀ (mul_pos (surfaceArea_pos _ _ hi) hT)).mpr
      rw [show (truncationHeight d.length (Q i))⁻¹ *
        ((n i + 1 : ℝ)^2 / (g i : ℝ)) *
        (surfaceArea (g i) (n i) * truncationHeight d.length (Q i)) =
        ((n i + 1 : ℝ)^2 * surfaceArea (g i) (n i)) / (g i : ℝ) by
          field_simp [hg0.ne', hT.ne']]
      exact (le_div_iff₀ hg0).mpr hscale
  obtain ⟨C₀,I,bf,n₁,_hC₀,_hI,_hbf,_hn₁,hbase⟩ := sublinear_sharp_first_moment G H A B W D b d
  obtain ⟨g₀,_hg₀,hprob⟩ := eventually_all_cusps_probability G
  obtain ⟨C,hC,hbudget⟩ := expected_smooth_trace_budget G H A B W S R b d a.normBound a.normBound_nonneg
  have hboth : ∀ᶠ i : ℕ in atTop,
      Integrable (fun X => totalSmoothTrace A B W S R (g i) (n i) X b d.length (Q i)
        (fun x => x * ξ x)) (wpProbability G (g i) (n i)) ∧
      |expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x => x * ξ x) -
        firstCorrection G H A (n i) (huangPolynomialTest b (Polynomial.X*p i))/(g i:ℝ)| ≤
        C * (err i + E i + corr i) := by
    filter_upwards [hgen,hn₁,hQ₂,hn.eventually (eventually_ge_atTop n₁),
      hτ.eventually (eventually_ge_atTop C₀), hg.eventually (eventually_ge_atTop g₀)]
      with i hgi hni hQi hnlarge hτlarge hglarge
    have hlin : C₀ * (n i + 1 : ℝ) ≤ g i :=
      (le_div_iff₀ (show 0 < (n i + 1 : ℝ) by positivity)).mp hτlarge
    obtain ⟨_, hbase', hsize, _⟩ := hbase (g i) (n i) hnlarge hlin
    have hbase'' : huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) (g i) (n i) 0
        (huangConvolutionTest b 1) d.length ≤ (g i : ℝ) := by
      simpa only [huangOrbitalRemainder, Finset.Icc_eq_empty (by decide : ¬1 ≤ (0 : ℕ)),
        Finset.sum_empty, sub_zero] using hbase'.trans hsize
    have hs : WP.Stable (g i) (n i) := by unfold WP.Stable; omega
    have hb := hbudget ξ hξ (g i) (n i) (Q i) hgi hni (by omega) (hprob (g i) hglarge (n i))
      (p i) (a.error (Q i)) (a.error_nonneg _) (a.degree _ (by omega)) (a.norm _)
      (a.sup_error _) hbase''
    simpa only [expectedSmoothTrace,totalSmoothTrace,dite_eq_left hs,err,E,corr] using hb
  refine ⟨σ, hσ', hboth.mono (fun _ h => h.1), ?_⟩
  have hcost : Tendsto (fun i => C * (err i / scale i + E i / scale i + corr i / scale i))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using ((hε.add hE).add hcorr).const_mul C
  have hdiff : Tendsto (fun i => expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i)
      (fun x => x * ξ x) / scale i -
      firstCorrection G H A (n i) (huangPolynomialTest b (Polynomial.X*p i))/(n i+1:ℝ)^2)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hcost
    filter_upwards [hboth,hgen,hpos] with i hi hg3 hsc
    have hg0 : (0 : ℝ) < g i := by exact_mod_cast (show 0 < g i by omega)
    have hr (x y : ℝ) : x / scale i - y / (n i + 1 : ℝ)^2 = (x - y / (g i : ℝ)) / scale i := by
      dsimp only [scale]
      field_simp [show (n i + 1 : ℝ) ≠ 0 by positivity, hg0.ne']
    rw [Real.norm_eq_abs, hr, abs_div, abs_of_pos hsc]
    exact (div_le_div_of_nonneg_right hi.2 hsc.le).trans_eq (by ring)
  have hcoeff := sublinear_source_correction_eta_limit G H A B W D b V n hn p ξ hξ
    (fun i => a.jetError (Q i)) (a.jet_tendsto.comp hQgrows) (fun i => a.jet_error (Q i))
  convert hdiff.add hcoeff using 1
  · funext i
    ring
  · simp only [zero_add]

end WP.V5.Spectral.NormalSourceMean
