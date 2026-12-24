import Papers.WP.Proof.Spectral.V5NumericalDefinitions

/-! The stronger radius of Appendix K.4 and its error at the observation scale. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics
open Filter Set Real
open scoped Topology

/-- The K.4 radius before the unit-width transition. -/
def residualObservationRadius (g c : ℝ) : ℝ :=
  3 + sqrt (log (1 / c) * log g / c)

/-- The radius has the two simultaneous scales needed in Corollary 16.2.
The second limit is relative to the logarithm of the vanishing observation
scale; the weaker K.17 radius limit alone does not provide it. -/
theorem residual_observation_radius_scales (g c : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) (hc : Tendsto c atTop (𝓝 0))
    (hcpos : ∀ᶠ i in atTop, 0 < c i)
    (hstrong : Tendsto (fun i => log (1 / c i) / (c i * log (g i))) atTop (𝓝 0)) :
    Tendsto (fun i => residualObservationRadius (g i) (c i) / log (g i)) atTop (𝓝 0) ∧
    Tendsto (fun i => c i * residualObservationRadius (g i) (c i) / log (1 / c i)) atTop atTop := by
  let T : ℕ → ℝ := fun i => log (1 / c i)
  let L : ℕ → ℝ := fun i => log (g i)
  let H : ℕ → ℝ := fun i => c i * L i / T i
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hg
  have hgood : ∀ᶠ i in atTop, 0 < c i ∧ 0 < T i ∧ 0 < L i := by
    filter_upwards [hcpos,hc.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hL.eventually (eventually_gt_atTop 0)] with i hci hcs hli
    refine ⟨hci,Real.log_pos ?_,hli⟩
    exact (lt_div_iff₀ hci).mpr (by simpa only [one_mul])
  have hH : Tendsto H atTop atTop := by
    have hpos : ∀ᶠ i in atTop, T i / (c i * L i) ∈ Ioi 0 :=
      hgood.mono fun i hi => div_pos hi.2.1 (mul_pos hi.1 hi.2.2)
    have hh : Tendsto (fun i => T i / (c i * L i)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hstrong,hpos⟩
    simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hh
  have hsqrt : Tendsto (fun i => sqrt (H i)) atTop atTop := tendsto_sqrt_atTop.comp hH
  have hr (i : ℕ) (hci : 0 < c i) (ht : 0 < T i) (hl : 0 < L i) :
      residualObservationRadius (g i) (c i) = 3 + (T i / c i) * sqrt (H i) := by
    have hmul : T i * L i / c i = (T i / c i)^2 * H i := by
      dsimp only [H]
      field_simp [hci.ne',ht.ne']
    change 3 + sqrt (T i * L i / c i) = _
    rw [hmul,sqrt_mul (sq_nonneg _),sqrt_sq (div_nonneg ht.le hci.le)]
  constructor
  · have hiL := tendsto_inv_atTop_zero.comp hL
    have hiH := tendsto_inv_atTop_zero.comp hsqrt
    have hlim : Tendsto (fun i => 3 * (L i)⁻¹ + (sqrt (H i))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,zero_add] using (hiL.const_mul 3).add hiH
    apply hlim.congr'
    filter_upwards [hgood] with i hi
    rw [hr i hi.1 hi.2.1 hi.2.2]
    change _ = (3 + T i / c i * sqrt (H i)) / L i
    rw [add_div, show (T i / c i * sqrt (H i)) / L i = sqrt (H i) / H i by
      dsimp only [H]
      field_simp [hi.1.ne',hi.2.1.ne',hi.2.2.ne'],sqrt_div_self,div_eq_mul_inv]
  · apply tendsto_atTop.mpr
    intro M
    filter_upwards [hgood,hsqrt.eventually (eventually_ge_atTop M)] with i hi hsi
    have he : c i * residualObservationRadius (g i) (c i) / T i =
        3 * (c i / T i) + sqrt (H i) := by
      rw [hr i hi.1 hi.2.1 hi.2.2]
      field_simp [hi.1.ne',hi.2.1.ne']
    change M ≤ c i * residualObservationRadius (g i) (c i) / T i
    rw [he]
    exact hsi.trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (div_nonneg hi.1.le hi.2.1.le)))

/-- Under (16.6), a fixed positive exponential cutoff factor at K.4's
radius is negligible compared with every fixed power of c. -/
theorem residual_observation_cutoff_little_o (g c : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) (hc : Tendsto c atTop (𝓝 0))
    (hcpos : ∀ᶠ i in atTop, 0 < c i)
    (hstrong : Tendsto (fun i => log (1 / c i) / (c i * log (g i))) atTop (𝓝 0))
    (a p : ℝ) (ha : 0 < a) :
    Tendsto (fun i => exp (-a * (c i * residualObservationRadius (g i) (c i))) /
      (c i)^p) atTop (𝓝 0) := by
  have hR := (residual_observation_radius_scales g c hg hc hcpos hstrong).2
  apply squeeze_zero' (hcpos.mono fun i hi => div_nonneg (exp_pos _).le (rpow_nonneg hi.le _)) _ hc
  filter_upwards [hcpos,hc.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hR.eventually (eventually_ge_atTop ((p+1)/a))] with i hi hi1 hri
  let T := log (1 / c i)
  have hT : 0 < T := by
    apply log_pos
    exact (lt_div_iff₀ hi).mpr (by simpa only [one_mul])
  have hprod : (p+1)*T ≤ a * (c i * residualObservationRadius (g i) (c i)) := by
    have hh := (le_div_iff₀ hT).mp hri
    calc
      _ = a * (((p+1)/a)*T) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hh ha.le
  rw [rpow_def_of_pos hi, ←exp_sub]
  have hlog : log (c i) = -T := by simp only [T, one_div, log_inv, neg_neg]
  calc
    _ ≤ exp (-T) := exp_le_exp.mpr (by rw [hlog]; nlinarith only [hprod])
    _ = c i := by rw [←hlog, exp_log hi]

end WP.V5.Stage1.CriticalMovingNumerics
