import Papers.WP.Proof.Spectral.ActualMovingTests.ScaleRegime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter Asymptotics Real
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.CriticalMeanProof
open scoped _root_.Topology

lemma full_moving_scale_positive (n : ℕ → ℕ)
    (hfull : Tendsto (fun g => cuspScale g (n g)*log (g:ℝ)) atTop atTop) :
    ∀ᶠ g : ℕ in atTop, 0<cuspScale g (n g) := by
  filter_upwards [hfull.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2] with g hp hg
  have hlg : 0<log (g:ℝ) := log_pos (by exact_mod_cast (show 1<g by omega))
  exact pos_of_mul_pos_left hp hlg.le

/-- The full source moving regime implies its weaker logarithmic assumption.
The real-log totalization at zero is never used to fake positivity. -/
lemma full_moving_log_small (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hfull : Tendsto (fun g => cuspScale g (n g)*log (g:ℝ)) atTop atTop) :
    (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)) := by
  have hpos := full_moving_scale_positive n hfull
  have hloglog : Tendsto (fun g : ℕ => log (log (g:ℝ))/log (g:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.comp_tendsto
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have hbounds : ∀ᶠ g : ℕ in atTop,
      0≤log (1/cuspScale g (n g))/log (g:ℝ) ∧
      log (1/cuspScale g (n g))/log (g:ℝ)≤log (log (g:ℝ))/log (g:ℝ) := by
    filter_upwards [hpos,hc.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
      hfull.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with g hp hc1 hprod hg
    have hlg : 0<log (g:ℝ) := log_pos (by exact_mod_cast (show 1<g by omega))
    have hinv : 1≤1/cuspScale g (n g) := (one_le_div hp).mpr (by linarith)
    have hupper : 1/cuspScale g (n g)≤log (g:ℝ) :=
      (div_le_iff₀ hp).mpr (by nlinarith)
    exact ⟨div_nonneg (log_nonneg hinv) hlg.le,
      div_le_div_of_nonneg_right (log_le_log (one_div_pos.mpr hp) hupper) hlg.le⟩
  apply (isLittleO_iff_tendsto' ?_).mpr
  · exact squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2) hloglog
  · filter_upwards [eventually_ge_atTop 2] with g hg
    have hlg : 0<log (g:ℝ) := log_pos (by exact_mod_cast (show 1<g by omega))
    intro hh
    exact False.elim (hlg.ne' hh)

/-- Keep all three original sigma restrictions, and derive both source
exponent inequalities without enlarging the admissible range. -/
lemma original_sigma_budgets (D₀ D₃ : ℕ) (hD₀ : 1≤D₀) (hD₃ : 1≤D₃) (σ : ℝ)
    (hσ : σ < min ((2*(D₃:ℝ))⁻¹) (min ((6*(D₀:ℝ))⁻¹) (1/4))) :
    σ*(D₃:ℝ)<1/2 ∧ 3*σ*(D₀:ℝ)<1/2 ∧ σ<1/4 := by
  have h3 : 0<2*(D₃:ℝ) := by
    have hh : (1:ℝ)≤D₃ := by exact_mod_cast hD₃
    linarith
  have h0 : 0<6*(D₀:ℝ) := by
    have hh : (1:ℝ)≤D₀ := by exact_mod_cast hD₀
    linarith
  have hh3 := (lt_div_iff₀ h3).mp (show σ<1/(2*(D₃:ℝ)) by simpa only [one_div] using (lt_min_iff.mp hσ).1)
  have hh0 := (lt_div_iff₀ h0).mp (show σ<1/(6*(D₀:ℝ)) by simpa only [one_div] using (lt_min_iff.mp (lt_min_iff.mp hσ).2).1)
  exact ⟨by nlinarith,by nlinarith,(lt_min_iff.mp (lt_min_iff.mp hσ).2).2⟩

/-- EVERY fixed source n0 and finite genus threshold is respected. This is
exactly the original additive Huang domain with s=n+1 and actual floor Q. -/
lemma original_huang_domain_eventually (n : ℕ → ℕ) (σ : ℝ) (hσ : 0<σ) (D₃ : ℕ)
    (hsmall : σ*(D₃:ℝ)<1/2)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g : ℕ in atTop, 0<cuspScale g (n g))
    (hlog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (Cadd : ℝ) (n₀ g₀ : ℕ) :
    ∀ᶠ g : ℕ in atTop, max 3 g₀≤g ∧ max 1 n₀≤n g ∧ 1≤huangPowerDegree σ g ∧
      Cadd*(n g+1:ℝ)^2+Cadd*(huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)≤(g:ℝ) := by
  have hs := moving_square_threshold n hc
  have hd := moving_degree_threshold n σ D₃ hc hsmall
  have hsum := (hs.add hd).const_mul Cadd
  simp only [zero_add,mul_zero] at hsum
  filter_upwards [hsum.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (max 3 g₀),
    (weak_moving_cusps_tendsto n hpos hlog).eventually (eventually_ge_atTop (max 1 n₀)),
    (huangPowerDegree_tendsto σ hσ).eventually (eventually_ge_atTop 1)] with g hsum hg hn hQ
  refine ⟨hg,hn,hQ,?_⟩
  have hg0 : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have heq : Cadd*((n g+1:ℝ)^2/(g:ℝ)+(huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)/(g:ℝ))=
      (Cadd*(n g+1:ℝ)^2+Cadd*(huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ))/(g:ℝ) := by ring
  rw [heq] at hsum
  simpa only [one_mul] using ((div_lt_iff₀ hg0).mp hsum).le

#print axioms full_moving_scale_positive
#print axioms full_moving_log_small
#print axioms original_sigma_budgets
#print axioms original_huang_domain_eventually
end WP.V5.Spectral.ActualMovingTests
