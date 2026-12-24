import Papers.WP.Proof.Spectral.Huang.Mean.CriticalMeanRates
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalBaseMoment

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Real Filter
open scoped _root_.Topology

lemma sequence_cusp_envelope (g n : ℕ → ℕ) (c M : ℝ)
    (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) (hM : c<M) :
    ∀ᶠ i : ℕ in atTop,(n i+1:ℝ)≤M*sqrt (g i:ℝ) := by
  have hgen : Tendsto (fun i=>(g i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  have hsqrt : Tendsto (fun i=>sqrt (g i:ℝ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hgen
  have hi : Tendsto (fun i=>1/sqrt (g i:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  have hsum : Tendsto (fun i=>(n i+1:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) := by
    convert hc.add hi using 1
    · funext i;ring
    · simp
  filter_upwards [hsum.eventually (eventually_lt_nhds hM),hg.eventually (eventually_ge_atTop 1)]
    with i hi hg1
  have hg0 : (0:ℝ)<g i := by exact_mod_cast (show 0<g i by omega)
  exact ((div_lt_iff₀ (sqrt_pos.mpr hg0)).mp hi).le

lemma sequence_cusps_positive (g n : ℕ → ℕ) (c : ℝ) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) :
    ∀ᶠ i : ℕ in atTop,1≤n i := by
  filter_upwards [hc.eventually (eventually_gt_nhds (by linarith : c/2<c))] with i hi
  by_contra hn
  have hn0 : n i=0 := by omega
  rw [hn0,Nat.cast_zero,zero_div] at hi
  linarith

lemma sequence_cusps_le_genus (g n : ℕ → ℕ) (M : ℝ) (hM : 0<M)
    (hg : Tendsto g atTop atTop) (hn : ∀ᶠ i : ℕ in atTop,(n i+1:ℝ)≤M*sqrt (g i:ℝ)) :
    ∀ᶠ i : ℕ in atTop,n i≤g i := by
  filter_upwards [hn,hg.eventually (critical_linear_domain_nat M 0 hM (by norm_num))]
    with i hni hlin
  have hh := hlin (n i) 1 hni (by simp)
  omega

lemma envelope_square_ratio {M : ℝ} {g n : ℕ} (_hM : 0<M) (hg : 0<g)
    (hn : (n+1:ℝ)≤M*sqrt g) : (n+1:ℝ)^2/(g:ℝ)≤M^2 := by
  have hg0 : (0:ℝ)<g := by exact_mod_cast hg
  have hh : (n+1:ℝ)^2≤(M*sqrt g)^2 := by gcongr
  apply (div_le_iff₀ hg0).mpr
  nlinarith [sq_sqrt hg0.le]

lemma approximation_trace_cost_sequence {b : HuangBump} {m : ℕ} {ξ : ℝ → ℝ}
    (a : SmoothPolynomialApproximation b m ξ) (σ : ℝ) (hσ : 0<σ) (hσ2 : 2*σ≤1)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : ∀ᶠ i : ℕ in atTop,n i≤g i) :
    Tendsto (fun i=>((g i:ℝ)+(n i:ℝ)*(huangPowerDegree σ (g i):ℝ)^2)*
      a.error (huangPowerDegree σ (g i))) atTop (𝓝 0) := by
  have hlim := ((huang_approximation_power_cost a σ hσ).comp hg).const_mul 2
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>by
    apply mul_nonneg
    · positivity
    · exact a.error_nonneg _)) _ hlim
  filter_upwards [hn,hg.eventually (huangPowerDegree_square_bound σ hσ2),
    hg.eventually (eventually_ge_atTop 1)] with i hng hQ hgi
  have hg0 : (0:ℝ)≤g i := Nat.cast_nonneg _
  have hg1 : (1:ℝ)≤g i := by exact_mod_cast hgi
  have hnr : (n i:ℝ)≤g i := by exact_mod_cast hng
  have hnumer : (g i:ℝ)+(n i:ℝ)*(huangPowerDegree σ (g i):ℝ)^2≤2*(g i:ℝ)^2 := by
    nlinarith [mul_le_mul hnr hQ (sq_nonneg _) hg0]
  exact (mul_le_mul_of_nonneg_right hnumer (a.error_nonneg _)).trans_eq (by dsimp only [Function.comp_def];ring)

lemma polynomial_error_tendsto_sequence (M σ : ℝ) (C0 D0 : ℕ)
    (hM : 0<M) (hsmall : 3*σ*D0<1/2) (g n Q : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hn : ∀ᶠ i : ℕ in atTop,(n i+1:ℝ)≤M*sqrt (g i:ℝ))
    (hQ : ∀ᶠ i : ℕ in atTop,(Q i:ℝ)≤(g i:ℝ)^σ) (hQgrows : Tendsto Q atTop atTop) :
    Tendsto (fun i=>criticalPolynomialError C0 D0 (g i) (n i) (Q i)) atTop (𝓝 0) := by
  have hp : 0<(1/2:ℝ)-3*σ*D0 := by linarith
  have hpower : Tendsto (fun i=>(g i:ℝ)^(3*σ*D0-1/2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop.comp hg : Tendsto (fun i=>(g i:ℝ)) atTop atTop)
    convert hh using 1
    funext i
    congr 1
    ring
  have hhalf : Tendsto (fun i=>(1/2:ℝ)^(Q i)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).comp hQgrows
  have hupper := (hpower.const_mul (2*M^3*(3*C0:ℝ)^(3*D0))).add (hhalf.const_mul (M^2))
  simp only [mul_zero,add_zero] at hupper
  apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>by unfold criticalPolynomialError;positivity)) _ hupper
  filter_upwards [hn,hQ,hg.eventually (eventually_ge_atTop 1)] with i hni hQi hgi
  exact critical_polynomial_error_bound M σ C0 D0 (g i) (n i) (Q i) hM (by omega) hni hQi

end WP.V5.Spectral.CriticalMeanProof
