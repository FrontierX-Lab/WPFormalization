import Papers.WP.Proof.Spectral.Huang.Mean.SequenceMeanRates
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Real Filter MeasureTheory DetectorProof
open scoped _root_.Topology

lemma area_ge_cusps (g n : ℕ) (hg : 3≤g) (_hn : 1≤n) : (n:ℝ) ≤ surfaceArea g n := by
  have hg0 : (1:ℝ)≤g := by exact_mod_cast (show 1≤g by omega)
  have hn0 : (0:ℝ)≤n := Nat.cast_nonneg _
  unfold surfaceArea
  have hh : (n:ℝ)≤2*(g:ℝ)-2+(n:ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ)≤2*Real.pi)
  have hh' : (n:ℝ)≤2*Real.pi*(n:ℝ) :=
    le_mul_of_one_le_left hn0 (by linarith [Real.two_le_pi])
  exact hh'.trans hm

lemma truncation_mass_tendsto_sequence (L : ℝ) (hL : 0<L) (g n Q : ℕ → ℕ)
    (hg : Tendsto g atTop atTop) (hn : ∀ᶠ i : ℕ in atTop,1≤n i)
    (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun i=>(n i:ℝ)/(surfaceArea (g i) (n i)*truncationHeight L (Q i))) atTop (𝓝 0) := by
  have hQR : Tendsto (fun i=>(Q i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hQ
  have hY : Tendsto (fun i=>truncationHeight L (Q i)) atTop atTop := by
    have hh := Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3)
      (tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hL hQR))
    simpa only [truncationHeight,Function.comp_def] using hh
  have hi : Tendsto (fun i=>1/truncationHeight L (Q i)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hY
  have hpos := hn.and (hg.eventually (eventually_ge_atTop 3))
  apply squeeze_zero' _ _ hi
  · filter_upwards [hpos] with i hgi
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (surfaceArea_pos _ _ hgi.2).le
      (by unfold truncationHeight;positivity))
  · filter_upwards [hpos] with i hgi
    have harea := area_ge_cusps (g i) (n i) hgi.2 hgi.1
    have ha0 := surfaceArea_pos (g i) (n i) hgi.2
    rw [←div_div]
    exact div_le_div_of_nonneg_right ((div_le_one ha0).mpr harea)
      (by unfold truncationHeight;positivity)

lemma bounded_count_loss_tendsto (c B : ℝ) (hc : 0<c) (Q : ℕ → ℕ)
    (hQ : Tendsto Q atTop atTop) (f : ℕ → ℝ)
    (hf0 : ∀ᶠ i : ℕ in atTop,0≤f i) (hfB : ∀ᶠ i : ℕ in atTop,f i≤B) :
    Tendsto (fun i=>exp (-c*(Q i:ℝ))*f i) atTop (𝓝 0) := by
  have hQR : Tendsto (fun i=>(Q i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hQ
  have he : Tendsto (fun i=>exp (-c*(Q i:ℝ))) atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero.comp
      (tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hc hQR))
    simpa only [neg_mul,exp_neg,Function.comp_def] using hh
  have hlim := he.const_mul B
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hf0] with i hi
    exact mul_nonneg (exp_pos _).le hi
  · filter_upwards [hfB] with i hi
    exact (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans_eq (mul_comm _ _)

end WP.V5.Spectral.CriticalMeanProof
