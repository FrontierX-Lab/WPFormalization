import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicCollapseScales

/-! The original first-order K and logarithmic scales at the subcubic
collapse cutoff. -/
noncomputable section
open Filter Set Asymptotics
open scoped Topology
namespace WP.V5.DenseGeometry
open WP WP.Analysis WP.RandomGeometry
open WP.V5.DenseScales WP.V5.DenseShifts WP.V5.DenseCapCount

theorem subcubic_collapse_K_asymptotic (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => (denseCollapseCutoffs P g (n g)).1 * (g : ℝ) / (n g : ℝ))
      atTop (𝓝 (2/5 : ℝ)) := by
  have h := (actual_epsilon_cusp_genus_ratio n hn).inv₀ (by norm_num : (5/2 : ℝ) ≠ 0)
  rw [show (5/2 : ℝ)⁻¹ = 2/5 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hgg hng
  have hg : 0 < (g : ℝ) := by exact_mod_cast hgg
  have hN : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hε := (dense_parameters_positive P g (n g) hgg hng).2.1
  dsimp [denseCollapseCutoffs]
  field_simp [hg.ne', hN.ne', hε.ne']

/-- The actual pre-sampling cutoff K satisfies the paper’s log K ∼ 2 log g.
Both original subcubic and collapse hypotheses are used. -/
theorem subcubic_collapse_log_K (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun g => Real.log (denseCollapseCutoffs P g (n g)).1 / Real.log (g : ℝ))
      atTop (𝓝 2) := by
  let K := fun g => (denseCollapseCutoffs P g (n g)).1
  have hratio := subcubic_collapse_K_asymptotic P n hn
  have hgen := eventually_ge_atTop (2 : ℕ)
  have hcusps := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hu : Tendsto (fun g => K g / (g : ℝ)^2) atTop (𝓝 0) := by
    have h := hratio.mul hsub
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hgen, hcusps] with g hg hn₂
    have hG : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hN : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g ≠ 0 by omega)
    change (K g * (g : ℝ) / (n g : ℝ)) * ((n g : ℝ)/(g : ℝ)^3) = K g / (g : ℝ)^2
    field_simp [hG, hN]
  have hl : Tendsto (fun g => K g * Real.log (g : ℝ)^4 / (g : ℝ)^2) atTop atTop := by
    apply (hratio.pos_mul_atTop (by norm_num : (0 : ℝ) < 2/5) hCollapse).congr'
    filter_upwards [hgen, hcusps] with g hg hn₂
    have hG : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hN : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g ≠ 0 by omega)
    change (K g * (g : ℝ) / (n g : ℝ)) * ((n g : ℝ)*Real.log (g : ℝ)^4/(g : ℝ)^3) =
      K g * Real.log (g : ℝ)^4 / (g : ℝ)^2
    field_simp [hG, hN]
  have hlogLog : Tendsto (fun g : ℕ => Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun g : ℕ => 2 - 4 * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)))
      atTop (𝓝 2) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlogLog.const_mul (4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hgen, hcusps, hl.eventually_ge_atTop 1] with g hg hn₂ hLower
    have hg₁ : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
    have hG : 0 < (g : ℝ) := zero_lt_one.trans hg₁
    have hlog : 0 < Real.log (g : ℝ) := Real.log_pos hg₁
    have hp := dense_parameters_positive P g (n g) (by omega) hn₂
    have hK : 0 < K g := inv_pos.mpr hp.2.1
    have hv : (g : ℝ)^2 ≤ K g * Real.log (g : ℝ)^4 := by
      simpa only [one_mul] using (le_div_iff₀ (sq_pos_of_pos hG)).mp hLower
    have h := Real.log_le_log (sq_pos_of_pos hG) hv
    rw [Real.log_mul hK.ne' (pow_ne_zero _ hlog.ne'), Real.log_pow, Real.log_pow] at h
    apply (le_div_iff₀ hlog).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlog.ne']
    change 2 * Real.log (g : ℝ) - 4 * Real.log (Real.log (g : ℝ)) ≤ Real.log (K g)
    norm_num at h
    linarith
  · filter_upwards [hgen, hcusps, hu.eventually_le_const (show (0 : ℝ) < 1 by norm_num)]
      with g hg hn₂ hUpper
    have hg₁ : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
    have hG : 0 < (g : ℝ) := zero_lt_one.trans hg₁
    have hlog : 0 < Real.log (g : ℝ) := Real.log_pos hg₁
    have hp := dense_parameters_positive P g (n g) (by omega) hn₂
    have hK : 0 < K g := inv_pos.mpr hp.2.1
    have hv : K g ≤ (g : ℝ)^2 := by
      simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hG)).mp hUpper
    have h := Real.log_le_log hK hv
    rw [Real.log_pow] at h
    exact (div_le_iff₀ hlog).mpr (by simpa only [Nat.cast_ofNat] using h)

/-- The original waist scale has an exact positive leading fourth-power
coefficient in the variable n/g³. -/
theorem subcubic_collapse_waist_fourth_asymptotic (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) :
    Tendsto (fun g => ((denseCollapseCutoffs P g (n g)).2.1)^4 / ((n g : ℝ)/(g : ℝ)^3))
      atTop (𝓝 (((5/2 : ℝ)^3 *
        (xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2)⁻¹)) := by
  have hC : 0 < (5/2 : ℝ)^3 *
      (xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2 := by
    unfold physicalP
    positivity [critical_x_pos, criticalB_pos]
  apply ((normalized_epsilonS_fourth P n hn).inv₀ hC.ne').congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hgg hng
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hN : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g ≠ 0 by omega)
  have hp := dense_parameters_positive P g (n g) hgg hng
  dsimp [denseCollapseCutoffs]
  field_simp [hg, hN, hp.2.1.ne', hp.2.2.2.2.ne']

end WP.V5.DenseGeometry
