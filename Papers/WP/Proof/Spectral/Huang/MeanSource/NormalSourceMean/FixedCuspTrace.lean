import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Smooth
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.FixedCuspRates
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Approximation
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Kernel

/-! At fixed positive cusp count the rescaled smooth trace gives the
first correction itself. Its positivity does not use a Radon realization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open Set Filter MeasureTheory Real Polynomial
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (Dsrc : ClassicalBorderedWPSource W A.bordered)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

include Dsrc in
/-- The literal constant-removed smooth trace at fixed positive cusp count
converges after multiplication by genus to the canonical weighted
functional in J.11. The proof uses the stronger fixed-cusp rates before
any Radon representation. -/
theorem fixed_cusp_scaled_smooth_trace_to_weighted
    (E : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    ∃ σ : ℝ, 0 < σ ∧
      Tendsto (fun g : ℕ => (g:ℝ)*expectedSmoothTrace A B W S R g n b d.length
        (huangPowerDegree σ g) (fun x => x*ξ x)) atTop (𝓝 (E.functional n ξ)) := by
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*E.exponent+2) ξ hξ
  let M : ℝ := n+1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨σ,hσ,hsmall,hPoly⟩ :=
    critical_actual_polynomial_trace_fixed_data G H A B W Dsrc b d M hM
  let Q : ℕ → ℕ := huangPowerDegree σ
  let p : ℕ → Polynomial ℝ := fun g => a.polynomial (Q g)
  let err : ℕ → ℝ := fun g => huangPolynomialRemainder G H A b g n (Q g) (p g) d.length
  let corr : ℕ → ℝ := fun g => (n:ℝ)/(surfaceArea g n*truncationHeight d.length (Q g))
  have hQ := huangPowerDegree_tendsto σ hσ
  have hQ2 : ∀ᶠ g in atTop, 2 ≤ Q g := hQ.eventually (eventually_ge_atTop 2)
  have hEnv : ∀ᶠ g : ℕ in atTop, (n+1:ℝ) ≤ M*sqrt (g:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hge : (1:ℝ) ≤ g := by exact_mod_cast hg
    exact le_mul_of_one_le_right hM.le (one_le_sqrt.mpr hge)
  have hBase := critical_actual_base_orbital_bound G H A B W Dsrc b d M hM
  have hSig : 2*σ ≤ 1 := by
    have hd : (1:ℝ) ≤ d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hd)]
  have hApprox : Tendsto (fun g : ℕ => (g:ℝ)*((g:ℝ)+(n:ℝ)*(Q g:ℝ)^2)*a.error (Q g))
      atTop (𝓝 0) := by
    have h := (huang_approximation_power_cost a σ hσ).const_mul (n+1:ℝ)
    rw [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun g => mul_nonneg (by positivity) (a.error_nonneg _))) _ h
    filter_upwards [huangPowerDegree_square_bound σ hSig] with g hg
    have he : (g:ℝ)+(n:ℝ)*(Q g:ℝ)^2 ≤ (n+1:ℝ)*g := by
      nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) n)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (a.error_nonneg _)).trans_eq (by ring)
  have hErr : Tendsto (fun g : ℕ => (g:ℝ)*err g) atTop (𝓝 0) := by
    have h := (fixed_cusp_scaled_error σ hσ d.coefficientBase d.degreeExponent n
      (by linarith : 3*σ*d.degreeExponent < 1)).const_mul a.normBound
    rw [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun g => mul_nonneg (by positivity) (abs_nonneg _))) _ h
    filter_upwards [hPoly,hQ2,hEnv] with g hPol hgQ hE
    have he := hPol n (Q g) (p g) a.normBound hn hgQ (huangPowerDegree_upper σ g) hE
      (a.degree _ (one_le_two.trans hgQ)) (a.norm _)
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)
  have hCorr := fixed_cusp_scaled_cutoff d.length (zero_lt_one.trans_le d.length_ge_one) n Q hQ
  obtain ⟨g₀,_,hprob⟩ := eventually_all_cusps_probability G
  obtain ⟨C,hC,hBudget⟩ := expected_smooth_trace_budget G H A B W S R b d a.normBound a.normBound_nonneg
  let f (g : ℕ) : ℝ := (g:ℝ)*expectedSmoothTrace A B W S R g n b d.length (Q g) (fun x => x*ξ x)
  let K g := E.functional n (fun x => (p g).eval x)
  have hBound : ∀ᶠ g : ℕ in atTop,
      |f g-K g| ≤ C*((g:ℝ)*((g:ℝ)+(n:ℝ)*(Q g:ℝ)^2)*a.error (Q g)+(g:ℝ)*err g+(g:ℝ)*corr g) := by
    filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop g₀,hQ2,hEnv,hBase]
      with g hg hg₀ hQg hEg hBg
    have hgPos : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hs : WP.Stable g n := by unfold WP.Stable; omega
    have h := (hBudget ξ hξ g n (Q g) hg hn (one_le_two.trans hQg) (hprob g hg₀ n) (p g) (a.error (Q g))
      (a.error_nonneg _) (a.degree _ (one_le_two.trans hQg)) (a.norm _) (a.sup_error _) (hBg n hEg)).2
    rw [← expectedSmoothTrace_of_stable A B W S R g n hs] at h
    have hk : firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p g)) = K g :=
      (E.polynomial n hn (p g)).symm
    rw [hk] at h
    have hh := mul_le_mul_of_nonneg_left h hgPos.le
    dsimp only [f]
    rw [show (g:ℝ)*expectedSmoothTrace A B W S R g n b d.length (Q g) (fun x => x*ξ x)-K g =
      (g:ℝ)*(expectedSmoothTrace A B W S R g n b d.length (Q g) (fun x => x*ξ x)-K g/g) by
        field_simp [hgPos.ne'],
      abs_mul,abs_of_nonneg hgPos.le]
    refine hh.trans_eq ?_
    dsimp only [err,corr]
    ring
  have hCost := (hApprox.add hErr).add hCorr
  simp only [add_zero] at hCost
  have hDiff : Tendsto (fun g => f g-K g) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hCost.const_mul C)
    exact hBound.mono (fun _ hg => by simpa only [Real.norm_eq_abs] using hg)
  have hJet := a.jet_tendsto.comp hQ
  have hKDiff : Tendsto (fun g => K g-E.functional n ξ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hJet.const_mul (E.normConstant*(n+1:ℝ)^2))
    apply Eventually.of_forall
    intro g
    simpa only [Real.norm_eq_abs,K,p,Function.comp_apply,Q] using E.continuity n hn (fun x => (p g).eval x) ξ
      (a.jetError (Q g)) (by simpa using (p g).contDiff_aeval (𝕜 := ℝ) (⊤:ℕ∞)) hξ.1 (a.jet_error (Q g))
  have hK : Tendsto K atTop (𝓝 (E.functional n ξ)) := by
    convert hKDiff.add tendsto_const_nhds using 1
    · funext g; ring
    · simp
  refine ⟨σ,hσ,?_⟩
  change Tendsto f atTop _
  convert hDiff.add hK using 1
  · funext g; ring
  · simp

/-- The trace weights and multiplier values are nonnegative on the tested interval. -/
theorem expected_weighted_smooth_trace_nonneg (g n Q : ℕ) (L : ℝ)
    (ξ : ℝ → ℝ) (hNonneg : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    0 ≤ expectedSmoothTrace A B W S R g n b L Q (fun x => x*ξ x) := by
  apply integral_nonneg
  intro X
  unfold totalSmoothTrace
  split_ifs with hs
  · unfold smoothRemovedTrace
    apply tsum_nonneg
    intro j
    apply mul_nonneg _ (integral_nonneg (fun _ => Complex.normSq_nonneg _))
    unfold exceptionalTerm
    split
    · norm_num
    · rename_i ell _
      split_ifs with h
      · have hx := MultiplierWindow.multiplier_range b ell h.1
        exact mul_nonneg hx.1 (hNonneg _ hx)
      · norm_num
  · norm_num

include Dsrc S R d in
/-- Positivity of the weighted correction on exceptional tests, obtained
by taking the limit of the actual positive fixed-cusp traces in J.11. -/
theorem fixed_cusp_weighted_positive
    (E : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (hNonneg : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    0 ≤ E.functional n ξ := by
  obtain ⟨σ, _, hLim⟩ := fixed_cusp_scaled_smooth_trace_to_weighted G H A B W Dsrc S R b d E n hn ξ hξ
  apply ge_of_tendsto hLim
  apply Eventually.of_forall
  intro g
  exact mul_nonneg (Nat.cast_nonneg _)
    (expected_weighted_smooth_trace_nonneg G H A B W S R b g n (huangPowerDegree σ g) d.length ξ hNonneg)

end WP.V5.Spectral.NormalSourceMean
