import Papers.WP.Proof.Spectral.Huang.RecordSource.ClosedCuspStep
import Papers.WP.Proof.Spectral.Huang.RecordSource.ShiftedOneVolumeEstimates
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedCuspStepLimit
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LeadingShiftedVolume
import Papers.WP.Proof.Critical.SurvivingMixedVolumeRatios
import Papers.WP.Proof.Volumes.V5VolumeRatiosProof

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.HigherOrder WP.V5.Spectral.RetainedProof
open WP.V5.Spectral.LeadingPantsVolumeProof Real Filter
open scoped Topology

/-- The numerator of the actual nonseparating ratio after adding one common
labelled zero-length slot to the dividing WP volume. -/
def nonseparatingVolumeNumerator {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) (x : ℝ) (g : ℕ) : ℝ :=
  normalizedShiftedOneVolume G (n + 1) 1 n 2 (fun _ => x) g

def nonseparatingVolumeDenominator {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n g : ℕ) : ℝ := (8 * Real.pi ^ 2) * (g : ℝ) * cuspVolume G g n / cuspVolume G g (n + 1)

def nonseparatingVolumeNumeratorSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) (x : ℝ) : PowerSeries ℝ :=
  normalizedShiftedOneVolumeSeries G (n + 1) 1 n 2 (fun _ => x)

def nonseparatingVolumeDenominatorSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) : PowerSeries ℝ :=
  if n = 0 then closedNormalizedCuspStepSeries P else
    normalizedShiftedOneVolumeSeries G (n + 1) 0 n 0 Fin.elim0

lemma nonseparatingVolumeNumerator_eq {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) (x : ℝ) (g : ℕ) : nonseparatingVolumeNumerator G n x g =
      (8 * Real.pi ^ 2) * (g : ℝ) *
        wpVolume G (g - 1) (n + 2) (Fin.append (fun _ => 0) (fun _ : Fin 2 => x)) / cuspVolume G g (n + 1) := by
  unfold nonseparatingVolumeNumerator normalizedShiftedOneVolume localShiftedRatio carrierBoundaryLengths
  ring

lemma nonseparatingVolumeDenominator_eq_shifted {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n g : ℕ) : nonseparatingVolumeDenominator G n g = normalizedShiftedOneVolume G (n + 1) 0 n 0 Fin.elim0 g := by
  have hLengths : carrierBoundaryLengths n (Fin.elim0 : Fin 0 → ℝ) = fun _ => 0 := by
    funext e
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) e
    simp only [carrierBoundaryLengths, Fin.append_left]
  unfold nonseparatingVolumeDenominator normalizedShiftedOneVolume localShiftedRatio
  rw [hLengths]
  change _ = _ * (cuspVolume G g n / cuspVolume G g (n + 1))
  exact mul_div_assoc _ _ _

lemma nonseparatingVolumeDenominatorSeries_constant {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) : PowerSeries.constantCoeff (nonseparatingVolumeDenominatorSeries G n) = 1 := by
  by_cases hn : n = 0
  · simp [nonseparatingVolumeDenominatorSeries, hn]
  · have ht := (fixed_inverse_cusp_step_tendsto G n).comp (tendsto_add_atTop_nat 3)
    have h : PowerSeries.coeff 0
        (normalizedShiftedOneVolumeSeries G (n + 1) 0 n 0 Fin.elim0) = 1 := by
      rw [normalizedShiftedOneVolumeSeries, PowerSeries.coeff_mk, localShiftedCoefficient,
        inverseLimitCoefficient_eq]
      simp only [pow_one, Fin.sum_univ_zero, sub_zero, Nat.add_zero, pow_zero, one_mul]
      change limUnder atTop (fun i => normalizedShiftedOneVolume G (n + 1) 0 n 0 Fin.elim0 (i + 3)) = 1
      simp_rw [← nonseparatingVolumeDenominator_eq_shifted]
      exact ht.limUnder_eq
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff, nonseparatingVolumeDenominatorSeries, ite_eq_right hn] using h

lemma nonseparatingVolume_quotient_eq {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n g : ℕ) (x : ℝ) (hg : 0 < g) (hDen : nonseparatingVolumeDenominator G n g ≠ 0) :
    nonseparatingVolumeNumerator G n x g / nonseparatingVolumeDenominator G n g =
      huangNonseparatingKernel G g n x := by
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold nonseparatingVolumeDenominator at hDen
  have hV := (div_ne_zero_iff.mp hDen).2
  have hVn := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hDen).1).2
  rw [nonseparatingVolumeNumerator_eq, nonseparatingVolumeDenominator, huangNonseparatingKernel]
  field_simp [hgR, hV, hVn, Real.pi_ne_zero]

/-- Both original ratio inputs have the same polynomial genus threshold. At
zero cusps the denominator uses the genuinely unmarked Gevrey sequence. -/
theorem nonseparating_volume_input_estimates {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n q : ℕ) (x : ℝ), 1 ≤ q → 0 ≤ x →
      let A := 128 * ((C * (q + 2) : ℕ) : ℝ) ^ C * ((n + 2 : ℕ) : ℝ)
      let W := (1 + 2 * x) ^ 2
      let E := exp x
      let D := nonseparatingVolumeDenominatorSeries G n
      let N := nonseparatingVolumeNumeratorSeries G n x
      (∀ i ≤ q, |PowerSeries.coeff i D| ≤ A ^ i) ∧
      (∀ i ≤ q, |PowerSeries.coeff i N| ≤ A ^ i * W ^ i * E) ∧
      ∀ g k : ℕ, 0 < g → A ≤ g → 1 ≤ k → k ≤ q →
        |nonseparatingVolumeDenominator G n g - truncationValue D k (1 / (g : ℝ))| ≤ A ^ k / (g : ℝ) ^ k ∧
        |nonseparatingVolumeNumerator G n x g - truncationValue N k (1 / (g : ℝ))| ≤ A ^ k / (g : ℝ) ^ k * W ^ k * E := by
  obtain ⟨Cn, hCn, hShifted⟩ := normalized_shifted_one_volume_estimates G
  obtain ⟨Cd, hCd, hClosed⟩ := actual_closed_normalized_cusp_step_estimates G
  let C := 2 * max Cn Cd
  have hC : 2 ≤ C := by dsimp [C]; have := le_max_left Cn Cd; omega
  have hDom (c q : ℕ) (hc : c ≤ max Cn Cd) :
      ((c * (q + 3) : ℕ) : ℝ) ^ c ≤ ((C * (q + 2) : ℕ) : ℝ) ^ C := by
    have hbase : c * (q + 3) ≤ C * (q + 2) := by
      dsimp [C]
      calc
        _ ≤ (max Cn Cd) * (2 * (q + 2)) := Nat.mul_le_mul hc (by omega)
        _ = _ := by ring
    have hbase₁ : (1 : ℝ) ≤ ((C * (q + 2) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (show 0 < C by omega) (show 0 < q + 2 by omega))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbase) _).trans
      (pow_le_pow_right₀ hbase₁ (by dsimp [C]; omega))
  refine ⟨C, hC, ?_⟩
  intro n q x hq hx
  let A := 128 * ((C * (q + 2) : ℕ) : ℝ) ^ C * ((n + 2 : ℕ) : ℝ)
  let W := (1 + 2 * x) ^ 2
  let E := exp x
  let D := nonseparatingVolumeDenominatorSeries G n
  let N := nonseparatingVolumeNumeratorSeries G n x
  let An := ((128 * (Cn * (q + 3)) ^ Cn : ℕ) : ℝ) * ((n + 1 : ℕ) + 1 : ℝ)
  let Ad := ((Cd * (q + 3) : ℕ) : ℝ) ^ Cd
  have hAn : An ≤ A := by
    have hh := mul_le_mul_of_nonneg_right (hDom Cn q (le_max_left _ _))
      (show 0 ≤ 128 * (n + 2 : ℝ) by positivity)
    convert hh using 1 <;> dsimp [An, A] <;> push_cast <;> ring
  have hAd : Ad ≤ A := by
    dsimp [A]
    exact (hDom Cd q (le_max_right _ _)).trans (by
      have h₁ : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 128)).trans
        (le_mul_of_one_le_right (by positivity) h₁))
  have hW : 0 ≤ W := sq_nonneg _
  have hE : 0 ≤ E := (exp_pos _).le
  have hNum := hShifted (n + 1) 1 n 2 q (fun _ => x) (by omega) (by omega) (by omega) (fun _ => hx)
  have hSum : (∑ _i : Fin 2, x) = 2 * x := by simp [two_mul]
  have hEeq : exp ((∑ _i : Fin 2, x) / 2) = E := by rw [hSum]; congr 1; ring
  have hDn : ∀ i ≤ q, |PowerSeries.coeff i D| ≤ A ^ i := by
    intro i hi
    by_cases hn : n = 0
    · subst n
      have hh := (hClosed q hq).1 i hi
      exact hh.trans (pow_le_pow_left₀ (by dsimp [Ad]; positivity) hAd i)
    · have hh := (hShifted (n + 1) 0 n 0 q Fin.elim0 (by omega) (by omega) (by omega) (fun i => i.elim0)).1 i hi
      have h' : |PowerSeries.coeff i D| ≤ An ^ i := by
        simpa only [D, nonseparatingVolumeDenominatorSeries, ite_eq_right hn, Fin.sum_univ_zero,
          add_zero, one_pow, zero_div, exp_zero, mul_one] using hh
      exact h'.trans (pow_le_pow_left₀ (by dsimp [An]; positivity) hAn i)
  have hNn : ∀ i ≤ q, |PowerSeries.coeff i N| ≤ A ^ i * W ^ i * E := by
    intro i hi
    have hh := hNum.1 i hi
    rw [hEeq, hSum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by dsimp [An]; positivity) hAn i) (pow_nonneg hW _)) hE)
  refine ⟨hDn, hNn, ?_⟩
  intro g k hg hAg hk hkq
  have hDen : |nonseparatingVolumeDenominator G n g - truncationValue D k (1 / (g : ℝ))| ≤
      A ^ k / (g : ℝ) ^ k := by
    by_cases hn : n = 0
    · subst n
      have hh := (hClosed q hq).2 g k (hAd.trans hAg) hk hkq
      exact hh.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by dsimp [Ad]; positivity) hAd k) (by positivity))
    · have hh := (hShifted (n + 1) 0 n 0 q Fin.elim0 (by omega) (by omega) (by omega) (fun i => i.elim0)).2
        g k hg (hAn.trans hAg) hk hkq
      have hsmall : |nonseparatingVolumeDenominator G n g - truncationValue D k (1 / (g : ℝ))| ≤
          An ^ k / (g : ℝ) ^ k := by
        simpa only [D, nonseparatingVolumeDenominator_eq_shifted, nonseparatingVolumeDenominatorSeries,
          ite_eq_right hn, Fin.sum_univ_zero, add_zero, one_pow, zero_div, exp_zero, mul_one] using hh
      exact hsmall.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by dsimp [An]; positivity) hAn k) (by positivity))
  have hh := hNum.2 g k hg (hAn.trans hAg) hk hkq
  rw [hEeq, hSum] at hh
  exact ⟨hDen, hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by dsimp [An]; positivity) hAn k) (by positivity))
    (pow_nonneg hW _)) hE)⟩

end WP.V5.Spectral.RecordsProof

open scoped Topology

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.LeadingPantsVolumeProof Real Finset Filter

/-- The zero-density all-cusp volume estimate supplies the ordinary leading
handle ratio, including n=0. This argument does not use the first correction. -/
private lemma nonseparating_fixed_handle_limit {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) : Tendsto (fun g : ℕ => cuspVolume G (g - 1) (n + 2) / cuspVolume G g n)
      atTop (𝓝 1) := by
  obtain ⟨C, _, g₀, hBound⟩ := volume_ratios_genus_all_cusps P
  let ℓ (g : ℕ) := (n : ℝ) / (g : ℝ)
  have hRel := WP.V5.Stage1.VolumeRatios.relative_tendsto_one id
    (fun g => (volumeModel P g n / volumeModel P (g - 1) (n + 2)) / profileB (ℓ g))
    tendsto_id C g₀ (fun g hg => hBound g hg n)
  have hB := WP.Critical.surviving_profile_B_zero ℓ (fun _ => by dsimp [ℓ]; positivity)
    (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
  have h := (hRel.mul hB).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
  simp only [one_mul, inv_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with g hg
  change (((volumeModel P g n / volumeModel P (g - 1) (n + 2)) / profileB (ℓ g)) * profileB (ℓ g))⁻¹ = _
  rw [div_mul_cancel₀ _ (Analysis.volume_profile_B_pos _ (by dsimp [ℓ]; positivity)).ne', inv_div,
    Geometry.cuspVolume_eq_volumeModel P G (g - 1) (n + 2) (by unfold Stable; omega),
    Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]

/-- The literal nonseparating kernel tends to the square of the original
physical boundary profile, by the handle and two-boundary ratios alone. -/
theorem nonseparating_physical_leading_limit {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun g : ℕ => huangNonseparatingKernel G g n x) atTop (𝓝 (boundaryFactor 0 x ^ 2)) := by
  let L := carrierBoundaryLengths n (fun _ : Fin 2 => x)
  have hL (i : Fin (n + 2)) : 0 ≤ L i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [L, carrierBoundaryLengths, Fin.append_left, le_refl]
    · simpa only [L, carrierBoundaryLengths, Fin.append_right] using hx
  have hBoundary := (fixed_boundary_profile_tendsto G (n + 2) (by omega) L hL).comp
    (tendsto_sub_atTop_nat 1)
  have hProduct : (∏ i, boundaryFactor 0 (L i)) = boundaryFactor 0 x ^ 2 := by
    rw [carrier_boundary_profile_product]
    simp
  rw [hProduct] at hBoundary
  have hHandle := nonseparating_fixed_handle_limit G n
  have h := hBoundary.mul hHandle
  simp only [mul_one] at h
  have hNe : ∀ᶠ g : ℕ in atTop, cuspVolume G (g - 1) (n + 2) ≠ 0 := by
    have hh := (fixed_cusp_step_tendsto G (n + 2)).eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hh] with g hg
    exact (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hg).2).2
  apply h.congr'
  filter_upwards [hNe] with g hV
  change (wpVolume G (g - 1) (n + 2) L / cuspVolume G (g - 1) (n + 2)) *
    (cuspVolume G (g - 1) (n + 2) / cuspVolume G g n) =
    wpVolume G (g - 1) (n + 2) L / cuspVolume G g n
  rw [← mul_div_assoc, div_mul_cancel₀ _ hV]

end WP.V5.Spectral.RecordsProof
