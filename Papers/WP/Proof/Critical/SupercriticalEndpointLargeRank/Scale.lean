import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointAuxiliary
import Papers.WP.Proof.Volumes.VolumeRatiosGenus
import Papers.WP.Proof.Volumes.DiagonalChainAlgebra

/-! The exact saddle normalizes both the large-rank length budget and the
one-genus exchange in Appendix Q.1. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace WP.V5.EndpointLargeRank
open WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

/-- The actual integer saddle eventually lies above any fixed interior
radius, with a joint density threshold valid for every qualifying pair. -/
theorem endpoint_saddle_uniform_cutoff (b : ℝ) (hb : b ∈ Ioo 0 xCritical) :
    ∃ M : ℝ, 0 < M ∧ ∀ g n : ℕ, 1 ≤ g → M ≤ (n : ℝ) / g →
      2 ≤ n ∧ primitiveSaddleX g n ∈ Ioo b xCritical := by
  obtain ⟨hY, hXY⟩ := inverseY_branch b ⟨hb.1.le, hb.2⟩
  let d := density (inverseY b)
  have hd : 0 ≤ d := density_nonneg _ hY
  refine ⟨2 * (d + 1), by linarith, ?_⟩
  intro g n hg hn
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hgpos : 0 < (g : ℝ) := by linarith
  have hN : 2 * (d + 1) * (g : ℝ) ≤ n := (le_div_iff₀ hgpos).mp hn
  have hn' : (2 : ℝ) ≤ n := by
    nlinarith [mul_nonneg hd (show 0 ≤ (g : ℝ) by positivity)]
  have hn₂ : 2 ≤ n := by exact_mod_cast hn'
  let l : ℝ := 2 * ((n - 1 : ℕ) : ℝ) / (2 * (g : ℝ) - 1)
  have hden : 0 < 2 * (g : ℝ) - 1 := by linarith
  have hl : 0 ≤ l := div_nonneg (by positivity) hden.le
  have hdl : d < l := by
    apply (lt_div_iff₀ hden).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith [mul_nonneg hd (show 0 ≤ (g : ℝ) by positivity)]
  have hYl : densityY l ∈ Ico (0 : ℝ) y₀ := (densityY_spec l hl).1
  have hlt : inverseY b < densityY l :=
    (density_strictMonoOn.lt_iff_lt hY hYl).mp (by
      rw [(densityY_spec l hl).2]
      exact hdl)
  refine ⟨hn₂, ?_, (general_planar_saddle_mem g n hg hn₂).2⟩
  change b < XR (densityY l)
  rw [← hXY]
  exact XR_strictMonoOn hY.2.le hYl.2.le hlt

/-- The three scalar inputs to the large-rank argument hold uniformly at the
actual integer saddle. In particular, the one-genus exchange retains its
square-root gain and is not replaced by the all-density O(1) bound. -/
theorem endpoint_large_rank_scales (P : PsiTheory) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → M ≤ (n : ℝ) / g →
        0 < denseEpsilon g n ∧ denseEpsilon g n ≤ 1 ∧
        (n : ℝ) * denseEpsilon g n ≤ 5 * (g : ℝ) ∧
        0 < volumeModel P g n ∧
        volumeModel P (g - 1) (n + 2) / volumeModel P g n ≤
          C * Real.sqrt (denseEpsilon g n) := by
  obtain ⟨c, C₁, tilt, x₀, _, hC₁, hTilt, hx₀, hx₀c, hAux⟩ :=
    endpoint_auxiliary_bounds_proved
  have hMean := epsilon_mean_critical.eventually (Iio_mem_nhds (by norm_num : (5/4 : ℝ) < 2))
  rw [eventually_nhdsWithin_iff] at hMean
  obtain ⟨δ, hδ, hδmean⟩ := Metric.mem_nhds_iff.mp hMean
  let b := max x₀ (xCritical - δ / 2)
  have hb : b ∈ Ioo (0 : ℝ) xCritical :=
    ⟨hx₀.trans_le (le_max_left _ _), max_lt hx₀c (by linarith)⟩
  obtain ⟨M, hM, hRadius⟩ := endpoint_saddle_uniform_cutoff b hb
  obtain ⟨A, _, N, hExchange⟩ := volume_ratios_genus_at_extraction_density P
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * A)
  let C := 4 / Real.pi ^ 2 * C₁
  refine ⟨C, M, by dsimp [C]; positivity, hM, max 3 (max N K), le_max_left _ _, ?_⟩
  intro g n hg hng
  have hg3 := (le_max_left 3 (max N K)).trans hg
  have hg1 : 1 ≤ g := by omega
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hgpos : 0 < (g : ℝ) := by linarith
  obtain ⟨hn, hx⟩ := hRadius g n hg1 hng
  let x := primitiveSaddleX g n
  let ε := denseEpsilon g n
  have hx0 : 0 < x := hb.1.trans hx.1
  have hx0c : x < xCritical := hx.2
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one critical_x_pos).mpr hx0c)
  have hε1 : ε ≤ 1 := by
    change 1 - x / xCritical ≤ 1
    linarith [div_nonneg hx0.le critical_x_pos.le]
  have hxNear : x ∈ Metric.ball xCritical δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx0c)]
    have hxLeft := (le_max_right x₀ (xCritical - δ / 2)).trans_lt hx.1
    change xCritical - δ / 2 < x at hxLeft
    linarith
  have hMean' : ε * Psi x < 2 := hδmean hxNear hx0c
  have hComplex := primitive_complexity g hg1
  have hCenter := exact_saddle_center g n hg1 hn
  rw [hComplex, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hCenter
  change (n : ℝ) - 1 = (2 * (g : ℝ) - 1) * Psi x at hCenter
  have hScale : (n : ℝ) * ε ≤ 5 * (g : ℝ) := by
    have hProd : ε * ((n : ℝ) - 1) = (2 * (g : ℝ) - 1) * (ε * Psi x) := by
      rw [hCenter]
      ring
    have hle := mul_le_mul_of_nonneg_left hMean'.le (show 0 ≤ 2 * (g : ℝ) - 1 by linarith)
    nlinarith
  have hρUpper : endpointRho x ≤ C₁ * Real.sqrt ε := by
    have hAux' := (hAux x ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩ 0
      ⟨le_rfl, mul_nonneg hTilt.le hε.le⟩).2
    simpa only [EndpointBounds, Real.exp_zero, mul_one, ε, denseEpsilon, x] using hAux'.2.1
  let l : ℝ := 2 * ((n - 1 : ℕ) : ℝ) / complexity g 1
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hY : densityY l ∈ Ico (0 : ℝ) y₀ := (densityY_spec _ hl).1
  have hX : XR (densityY l) = x := by
    dsimp only [l, x, primitiveSaddleX]
    rw [hComplex]
  have hρ : 0 < endpointRho x := by
    rw [endpointRho, inverseY_eq_of_root x _ hY.2.le hX]
    exact r_pos _ hY
  have hProfile : profileB l = Real.pi ^ 2 / (2 * endpointRho x) := by
    rw [volume_profile_B_physical l hl, volumeProfileBPhysical, endpointRho,
      inverseY_eq_of_root x _ hY.2.le hX]
  have hBp : 0 < profileB l := volume_profile_B_pos l hl
  have hParent := diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)
  have hChild := diagonal_volume_pos_nonempty P (g - 1) (n + 2)
    (by omega) (by unfold Stable; omega)
  have hgN := (le_max_left N K).trans ((le_max_right 3 (max N K)).trans hg)
  have hgK := (le_max_right N K).trans ((le_max_right 3 (max N K)).trans hg)
  have hA : A / (g : ℝ) ≤ 1/2 :=
    (div_le_iff₀ hgpos).mpr (by linarith [hK.trans_le (by exact_mod_cast hgK : (K : ℝ) ≤ g)])
  have hLow : (1 : ℝ)/2 ≤
      (volumeModel P g n / volumeModel P (g - 1) (n + 2)) / profileB l := by
    exact (by
      have h := (abs_le.mp (hExchange g hgN n (by omega))).1
      change - (A / (g : ℝ)) ≤
        (volumeModel P g n / volumeModel P (g - 1) (n + 2)) / profileB l - 1 at h
      linarith)
  refine ⟨hε, hε1, hScale, hParent, ?_⟩
  calc
    _ ≤ 2 / profileB l := by
      apply (div_le_div_iff₀ hParent hBp).mpr
      have h := (le_div_iff₀ hChild).mp ((le_div_iff₀ hBp).mp hLow)
      linarith
    _ = (4 / Real.pi ^ 2) * endpointRho x := by
      rw [hProfile]
      field_simp
      <;> ring
    _ ≤ C * Real.sqrt ε := by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hρUpper (by positivity)

end WP.V5.EndpointLargeRank
