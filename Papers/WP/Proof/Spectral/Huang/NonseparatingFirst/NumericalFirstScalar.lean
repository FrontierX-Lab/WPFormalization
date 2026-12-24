import Papers.WP.Proof.Volumes.FirstCorrection.SecondGenusZero
import Papers.WP.Proof.Volumes.FirstCorrection.CanonicalFirstLimit
import Papers.WP.Proof.Volumes.FirstCorrection.ActualSecondOrderSequences
import Papers.WP.Proof.Volumes.BoundaryPolynomial

/-! Exact first large-genus coefficients for the original normalized WP numerics. -/

noncomputable section
open Filter Set
open scoped Topology
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.HigherOrder

lemma complexity_over_genus_tendsto_two (p : ℕ) :
    Tendsto (fun g : ℕ => (complexity g p : ℝ) / (g : ℝ)) atTop (𝓝 2) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((p : ℝ) - 2)).const_add (2 : ℝ)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  have hc : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg₀ : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  rw [hc]
  field_simp [hg₀]
  <;> ring

lemma scaled_genus_limit_from_complexity (F : ℕ → ℝ) (p : ℕ) (A B : ℝ)
    (h : Tendsto (fun g : ℕ => (complexity g p : ℝ) * (F g - A)) atTop (𝓝 B)) :
    Tendsto (fun g : ℕ => (g : ℝ) * (F g - A)) atTop (𝓝 (B / 2)) := by
  apply (h.div (complexity_over_genus_tendsto_two p) (by norm_num)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  have hg₀ : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hc : (complexity g p : ℝ) ≠ 0 := by
    exact_mod_cast (show complexity g p ≠ 0 by unfold complexity; omega)
  change (complexity g p : ℝ) * (F g - A) / ((complexity g p : ℝ) / g) = _
  field_simp [hc, hg₀]

lemma actual_profile_genus_first_limit (P : PsiTheory) (d : List ℕ) (hd : 1 ≤ d.length) :
    Tendsto (fun g : ℕ => (g : ℝ) * (profile P g d 0 - 1)) atTop
      (𝓝 (-degreeCorrection d 0 / 2)) := by
  let h : ℕ → ℝ := fun g => complexity g d.length
  have ht : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop d.length
  have hz : (0 : ℝ) ∈ Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  obtain ⟨D, hD, N, hN⟩ := (profile_has_canonical_expansion_of_recursiveRemainder P
    (canonical_uniform_recursive_remainders P) d hd 0 hz) 1
  apply scaled_genus_limit_from_complexity (p := d.length)
  have hd0 : Tendsto (fun g => D / h g) atTop (𝓝 0) := ht.const_div_atTop _
  apply real_tendsto_of_abs_error_independent _ _ _ hd0
  filter_upwards [eventually_ge_atTop N] with g hg
  obtain ⟨hp, he⟩ := hN g hg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one,
    profileCoefficient_zero, pow_one, profileCoefficient_one P 0 hz, Nat.reduceAdd] at he
  change |profile P g d 0 - (1 + (-degreeCorrection d 0) / h g)| ≤ D / (h g)^2 at he
  have hid : (h g) * (profile P g d 0 - 1) - -degreeCorrection d 0 =
      (h g) * (profile P g d 0 - (1 + (-degreeCorrection d 0) / h g)) := by
    field_simp [show h g ≠ 0 from hp.ne']
    ring
  change |h g * (profile P g d 0 - 1) - -degreeCorrection d 0| ≤ D / h g
  rw [hid, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by field_simp [show h g ≠ 0 from hp.ne'] <;> ring)

lemma genusCorrection_eq_volume_ratio (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) :
    genusCorrection P g n 0 = volumeModel P (g - 1) (n + 2) / volumeModel P g n := by
  have hW (a b : ℕ) : W P a b 0 = (4 : ℝ)^a * (volumeModel P a b / 4 ^ dimension a b) := by
    have he := mixedBracket_eq_scaled_normalized_zero P a (List.replicate b 0)
    simp only [List.length_replicate] at he
    change volumeModel P a b = _ at he
    rw [W, he, mul_div_cancel_left₀ _ (by positivity : (4 : ℝ) ^ dimension a b ≠ 0)]
  rw [genusCorrection_of_pos P g n 0 (by omega), hW, hW]
  have hd : dimension g n = dimension (g - 1) (n + 2) + 1 := by unfold dimension; omega
  have hg' : g = (g - 1) + 1 := by omega
  conv_lhs =>
    rw [hd]
    congr
    · skip
    · congr
      · rw [hg', pow_succ]
      · rw [pow_succ]
  have h4 : (4 : ℝ) ^ dimension (g - 1) (n + 2) ≠ 0 := by positivity
  have h4g : (4 : ℝ) ^ (g - 1) ≠ 0 := by positivity
  by_cases hV : volumeModel P g n = 0
  · simp [hV]
  · field_simp [h4, h4g, hV]

lemma large_handle_first_pos (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun g : ℕ => (g : ℝ) *
      (volumeModel P (g - 1) (p + 2) / volumeModel P g p - 1)) atTop
      (𝓝 ((3 - 2 * (p : ℝ)) / Real.pi ^ 2)) := by
  have hs := (actualGenus_secondOrder P p hp).first_limit (Analysis.complexity_real_tendsto_atTop p)
  rw [genusCoefficient_one P p 0 ⟨le_rfl,y₀_pos.le⟩, alpha_zero_parameter_proved] at hs
  have h := scaled_genus_limit_from_complexity _ p 1 _ hs
  rw [show -((4 * (p : ℝ) - 6) / Real.pi ^ 2) / 2 =
    (3 - 2 * (p : ℝ)) / Real.pi ^ 2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  rw [genusCorrection_eq_volume_ratio P g p hg]

lemma first_residual_tendsto {F : ℕ → ℝ} {A L : ℝ}
    (h : Tendsto (fun g : ℕ => (g : ℝ) * (F g - A)) atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 A) := by
  have hg : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (h.mul (tendsto_inv_atTop_zero.comp hg)).add_const A
  simp only [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hn
  have hg₀ : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  change (g : ℝ) * (F g - A) * ((g : ℝ)⁻¹) + A = _
  field_simp [hg₀]
  ring

lemma first_residual_after_predecessor {F : ℕ → ℝ} {A L : ℝ}
    (h : Tendsto (fun g : ℕ => (g : ℝ) * (F g - A)) atTop (𝓝 L)) :
    Tendsto (fun g : ℕ => (g : ℝ) * (F (g - 1) - A)) atTop (𝓝 L) := by
  have hg : Tendsto (fun g : ℕ => (((g - 1 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat 1)
  have hr : Tendsto (fun g : ℕ => 1 + ((g - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_inv_atTop_zero.comp hg).const_add (1 : ℝ)
  have ht := hr.mul (h.comp (tendsto_sub_atTop_nat 1))
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hn
  have hg₀ : (((g - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show g - 1 ≠ 0 by omega)
  change (1 + ((g - 1 : ℕ) : ℝ)⁻¹) * (((g - 1 : ℕ) : ℝ) * (F (g - 1) - A)) = _
  field_simp [hg₀]
  rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  ring

private lemma first_residual_div {F G : ℕ → ℝ} {L M : ℝ}
    (hf : Tendsto (fun g : ℕ => (g : ℝ) * (F g - 1)) atTop (𝓝 L))
    (hg : Tendsto (fun g : ℕ => (g : ℝ) * (G g - 1)) atTop (𝓝 M)) :
    Tendsto (fun g : ℕ => (g : ℝ) * (F g / G g - 1)) atTop (𝓝 (L - M)) := by
  have ht := first_residual_tendsto hg
  have hv := (hf.sub hg).div ht one_ne_zero
  simp only [div_one] at hv
  apply hv.congr'
  filter_upwards [ht.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with g hg₀
  change ((g : ℝ) * (F g - 1) - (g : ℝ) * (G g - 1)) / G g = _
  field_simp [hg₀]
  ring

private lemma unmarked_cusp_first_complexity (P : PsiTheory) :
    Tendsto (fun g : ℕ => (complexity g 0 : ℝ) * (cuspCorrection P g 0 0 - 1)) atTop
      (𝓝 (cuspCoefficient P 0 0 1)) := by
  let h : ℕ → ℝ := fun g => complexity g 0
  have ht : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop 0
  obtain ⟨C, B, c, N, hC, hB, hc, herr⟩ := unmarked_cusp_gevrey_two_sequence P
  let D := C * B ^ 2 * 4
  have hd : Tendsto (fun g => D / h g) atTop (𝓝 0) := ht.const_div_atTop _
  apply real_tendsto_of_abs_error_independent _ _ _ hd
  filter_upwards [eventually_ge_atTop N, ht.eventually_ge_atTop ((1 / c)^2)] with g hg hbig
  obtain ⟨hh, hcost⟩ := herr g hg
  have hwindow : (1 : ℝ) ≤ c * Real.sqrt (h g) := by
    have hprod := mul_le_mul_of_nonneg_left hbig (sq_nonneg c)
    have h1 : c ^ 2 * (1 / c) ^ 2 = 1 := by field_simp [hc.ne']
    rw [h1] at hprod
    have hsq := Real.sq_sqrt hh.le
    nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg (h g))]
  have he := hcost 1 (by simpa only [Nat.cast_one] using hwindow)
  simp only [Analysis.inversePowerTruncation, formalCusp, PowerSeries.coeff_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one,
    cuspCoefficient_zero, pow_one] at he
  norm_num only [Nat.reduceAdd, Nat.add_one_sub_one, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_one] at he
  change |cuspCorrection P g 0 0 - (1 + cuspCoefficient P 0 0 1 / h g)| ≤ D / (h g)^2 at he
  have hEq : h g * (cuspCorrection P g 0 0 - 1) - cuspCoefficient P 0 0 1 =
      h g * (cuspCorrection P g 0 0 - (1 + cuspCoefficient P 0 0 1 / h g)) := by
    field_simp [show h g ≠ 0 from hh.ne']
    ring
  change |h g * (cuspCorrection P g 0 0 - 1) - cuspCoefficient P 0 0 1| ≤ D / h g
  rw [hEq, abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left he hh.le).trans_eq (by change 0 < h g at hh; field_simp [hh.ne'] <;> ring)

private lemma genusCorrection_closed_factor (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) :
    genusCorrection P g 0 0 = genusCorrection P g 1 0 *
      cuspCorrection P (g - 1) 2 0 / cuspCorrection P g 0 0 := by
  rw [genusCorrection_of_pos _ _ _ _ (by omega), genusCorrection_of_pos _ _ _ _ (by omega)]
  unfold cuspCorrection
  have he : complexity (g - 1) 2 = complexity g 0 := by unfold complexity; omega
  rw [he]
  have hp : (0 : ℝ) < complexity g 0 := by
    exact_mod_cast (show 0 < complexity g 0 by unfold complexity; omega)
  have hA : A 0 ≠ 0 := A_ne_zero_closed 0 ⟨le_rfl, y₀_pos.le⟩
  have h₁ := (W_pos P g 1 (by omega) (by unfold Stable; omega) 0 ⟨le_rfl, y₀_pos.le⟩).ne'
  have h₃ := (W_pos P (g - 1) 3 (by omega) (by unfold Stable; omega) 0 ⟨le_rfl, y₀_pos.le⟩).ne'
  by_cases h₀ : W P g 0 0 = 0
  · simp [h₀]
  · field_simp [hp.ne', hA, h₁, h₃, h₀]

lemma large_handle_first (P : PsiTheory) (p : ℕ) :
    Tendsto (fun g : ℕ => (g : ℝ) *
      (volumeModel P (g - 1) (p + 2) / volumeModel P g p - 1)) atTop
      (𝓝 ((3 - 2 * (p : ℝ)) / Real.pi ^ 2)) := by
  by_cases hp : 1 ≤ p
  · exact large_handle_first_pos P p hp
  have hp₀ : p = 0 := by omega
  subst p
  have hC0 := scaled_genus_limit_from_complexity _ 0 1 _ (unmarked_cusp_first_complexity P)
  have hC2 := scaled_genus_limit_from_complexity _ 2 1 _
    ((actualCusp_secondOrder P 2 (by decide)).first_limit (Analysis.complexity_real_tendsto_atTop 2))
  have hC2s := first_residual_after_predecessor hC2
  have hG1 := scaled_genus_limit_from_complexity _ 1 1 _
    ((actualGenus_secondOrder P 1 (by decide)).first_limit (Analysis.complexity_real_tendsto_atTop 1))
  have h := first_residual_div (Analysis.first_scaled_limit_mul hG1 hC2s
    (first_residual_tendsto hC2s)) hC0
  rw [genusCoefficient_one P 1 0 ⟨le_rfl, y₀_pos.le⟩, alpha_zero_parameter_proved,
    cuspCoefficient_two_first_zero,
    cuspCoefficient_one P 0 0 ⟨le_rfl, y₀_pos.le⟩, transportBeta_zero_parameter_proved] at h
  have hn : -((4 * ((1 : ℕ) : ℝ) - 6) / Real.pi ^ 2) / 2 + ((1 / 2 : ℝ) / 2) -
      -((4 - 2 * ((0 : ℕ) : ℝ)) / Real.pi ^ 2 - 1 / 2) / 2 =
      (3 - 2 * ((0 : ℕ) : ℝ)) / Real.pi ^ 2 := by norm_num; ring
  rw [hn] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with g hg
  rw [← genusCorrection_closed_factor P g hg, genusCorrection_eq_volume_ratio P g 0 (by omega)]

end WP.V5.Spectral.NonseparatingFirstProof
