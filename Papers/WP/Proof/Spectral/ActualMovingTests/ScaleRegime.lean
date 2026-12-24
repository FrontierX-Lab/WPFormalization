import Papers.WP.Proof.Spectral.ActualMovingTests.Subpower
import Papers.WP.Proof.Spectral.V5NumericalStatements
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalMeanRates
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter Asymptotics Real
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.CriticalMeanProof
open scoped _root_.Topology

/-- The logarithmic moving regime quantitatively forces at least g^(1/4)
original marked cusps eventually. -/
lemma weak_moving_cusps_quarter_lower (n : ℕ → ℕ)
    (hpos : ∀ᶠ g : ℕ in atTop, 0<cuspScale g (n g))
    (hlog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) :
    ∀ᶠ g : ℕ in atTop, (g:ℝ)^(1/4:ℝ) ≤ (n g:ℝ) := by
  filter_upwards [hpos,eventually_ge_atTop 2,
    hlog.tendsto_div_nhds_zero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4))]
    with g hc hg hl
  have hg1 : (1:ℝ)<g := by exact_mod_cast (show 1<g by omega)
  have hg0 : (0:ℝ)<g := zero_lt_one.trans hg1
  have hgs : 0<sqrt (g:ℝ) := sqrt_pos.mpr hg0
  have hn : 0<(n g:ℝ) := by
    simpa only [cuspScale,zero_mul] using (lt_div_iff₀ hgs).mp hc
  have hle : log (1/cuspScale g (n g)) < (1/4:ℝ)*log (g:ℝ) :=
    (div_lt_iff₀ (log_pos hg1)).mp hl
  have heq : log (1/cuspScale g (n g))=log (g:ℝ)/2-log (n g:ℝ) := by
    rw [one_div,log_inv,cuspScale,log_div hn.ne' hgs.ne',log_sqrt hg0.le]
    ring
  rw [heq] at hle
  have hN : (1/4:ℝ)*log (g:ℝ)≤log (n g:ℝ) := by linarith
  rw [rpow_def_of_pos hg0,mul_comm]
  exact (exp_le_exp.mpr hN).trans_eq (exp_log hn)

/-- The source's weaker positive-scale/log regime already forces n->infinity,
so every fixed original n0 is eventually respected. -/
lemma weak_moving_cusps_tendsto (n : ℕ → ℕ)
    (hpos : ∀ᶠ g : ℕ in atTop, 0<cuspScale g (n g))
    (hlog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) :
    Tendsto n atTop atTop := by
  have hquarter : Tendsto (fun g : ℕ => (g:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun g : ℕ => (n g:ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (weak_moving_cusps_quarter_lower n hpos hlog) hquarter
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hreal.eventually (eventually_ge_atTop (N:ℝ))] with g hg
  exact_mod_cast hg

/-- The first original Huang smallness condition follows from actual c->0. -/
lemma moving_square_threshold (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => (n g+1:ℝ)^2/(g:ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun g : ℕ => sqrt (g:ℝ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun g : ℕ => 1/sqrt (g:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  have hsum : Tendsto (fun g : ℕ => (n g+1:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0) := by
    convert hc.add hinv using 1
    · funext g;dsimp [cuspScale];ring
    · simp
  have heq : (fun g : ℕ => ((n g+1:ℝ)/sqrt (g:ℝ))^2) =ᶠ[atTop]
      (fun g : ℕ => (n g+1:ℝ)^2/(g:ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with g hg
    rw [div_pow,sq_sqrt (Nat.cast_nonneg g)]
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0)] using (hsum.pow 2).congr' heq

/-- The SECOND original Huang threshold, with the literal floor degree. -/
lemma moving_degree_threshold (n : ℕ → ℕ) (σ : ℝ) (D₃ : ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hsmall : σ*(D₃:ℝ)<1/2) :
    Tendsto (fun g : ℕ => (huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)/(g:ℝ))
      atTop (𝓝 0) := by
  have hn := critical_cusp_envelope n 0 1 hc (by norm_num)
  have hpow : Tendsto (fun g : ℕ => (g:ℝ)^(σ*D₃-1/2)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (show 0<(1/2:ℝ)-σ*D₃ by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop) using 1
    funext g
    congr 1
    ring
  apply squeeze_zero' (Eventually.of_forall fun g => by positivity) _ hpow
  filter_upwards [hn,eventually_ge_atTop 1] with g hng hg
  have hg0 : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hgs : 0<sqrt (g:ℝ) := sqrt_pos.mpr hg0
  have hQ : (huangPowerDegree σ g:ℝ)^D₃≤(g:ℝ)^(σ*D₃) := by
    calc
      _ ≤ ((g:ℝ)^σ)^D₃ := by gcongr;exact huangPowerDegree_upper σ g
      _ = _ := (rpow_mul_natCast hg0.le σ D₃).symm
  calc
    _ ≤ (g:ℝ)^(σ*D₃)*sqrt (g:ℝ)/(g:ℝ) := by
      gcongr
      simpa only [one_mul] using hng
    _ = (g:ℝ)^(σ*D₃)/sqrt (g:ℝ) := by
      apply (div_eq_div_iff hg0.ne' hgs.ne').mpr
      rw [mul_assoc,← pow_two,sq_sqrt hg0.le]
    _ = (g:ℝ)^(σ*D₃-1/2) := by rw [rpow_sub hg0,← sqrt_eq_rpow]

#print axioms weak_moving_cusps_tendsto
#print axioms moving_square_threshold
#print axioms moving_degree_threshold
end WP.V5.Spectral.ActualMovingTests
