import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.Critical.SurvivingMixedVolumeRatios

/-! The original sublinear asymptotic of the spectral scale in Theorem 17.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry

open WP WP.RandomGeometry Filter Set
open scoped _root_.Topology ENNReal

/-- The scale `A_g` of (17.1) is asymptotic to the stated
`π n / (2 √(2g))` along arbitrary diverging genera and sublinear
diverging cusp counts. -/
theorem supercritical_scale_sublinear_arbitrary_genus (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun i : ℕ => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ => supercriticalScale P (gs i) (ns i) /
      (Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ))))) atTop (𝓝 1) := by
  have hshift : Tendsto
      (fun i => 2 * ((ns i - 1 : ℕ) : ℝ) / (2 * (gs i : ℝ) - 1)) atTop (𝓝 0) := by
    have ht := (hd.sub ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hg)).mul
      (primitive_genus_scale_tendsto_one.comp hg)
    simp only [sub_zero, zero_mul] at ht
    apply ht.congr'
    filter_upwards [hg.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with i hi hk
    exact (primitive_density_shift_identity (gs i) (ns i) hi hk).symm
  have hy : Tendsto
      (fun i => densityY (2 * ((ns i - 1 : ℕ) : ℝ) / (2 * (gs i : ℝ) - 1)))
      atTop (𝓝 (densityY 0)) := by
    apply (Analysis.chain_densityY_continuousOn 0 (mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hshift, ?_⟩)
    filter_upwards [hg.eventually_ge_atTop 1] with i hi
    have hgi : (1 : ℝ) ≤ (gs i : ℝ) := by exact_mod_cast hi
    change 0 ≤ 2 * ((ns i - 1 : ℕ) : ℝ) / (2 * (gs i : ℝ) - 1)
    exact div_nonneg (by positivity) (by linarith)
  have hzero : XR (densityY 0) = 0 := by
    simpa [planarDensitySaddle] using planar_density_saddle_zero
  have hX : Tendsto (fun i => primitiveSaddleX (gs i) (ns i)) atTop (𝓝 0) := by
    simpa only [primitiveSaddleX, Function.comp_def, hzero] using
      XR_continuous.continuousAt.tendsto.comp hy
  obtain ⟨_,hCont,hZero,_,_⟩ := super_moment_identity P
  have hDom : ∀ᶠ i : ℕ in atTop, primitiveSaddleX (gs i) (ns i) ∈ Ico 0 xCritical := by
    filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with i hgi hni
    have hx := (WP.V5.DenseCapCount.dense_parameters_positive P (gs i) (ns i) hgi hni).1
    exact ⟨hx.1.le,hx.2⟩
  have htX := tendsto_nhdsWithin_iff.mpr ⟨hX,hDom⟩
  have hM := (hCont 0 ⟨le_rfl,Analysis.xCritical_pos_parameter⟩).tendsto.comp htX
  rw [hZero] at hM
  have hC := WP.Critical.surviving_profile_C_zero _ (fun _ => by positivity) hd
  have hConst : Tendsto (fun _ : ℕ => (4 * Real.pi ^ 2 : ℝ)) atTop
      (𝓝 (4 * Real.pi ^ 2)) := tendsto_const_nhds
  have hRatio' : Tendsto (fun i : ℕ => (4 * Real.pi ^ 2 : ℝ) / profileC ((ns i : ℝ) / (gs i : ℝ)))
      atTop (𝓝 1) := by
    have hπ : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    simpa only [Pi.div_def,div_self hπ] using hConst.div hC hπ
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hN' : Tendsto (fun i : ℕ => 1 - 1 / (ns i : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sub_zero] using hOne.sub ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hn)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ((hN'.mul hRatio').mul hM)
  simp only [mul_one,Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with i hgi hni
  have hg₀ : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
  have hn₀ : 0 < (ns i : ℝ) := by exact_mod_cast (show 0 < ns i by omega)
  let M := areaMoment P 2 (primitiveSaddleX (gs i) (ns i))
  let nom := Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ)))
  have hM₀ : 0 ≤ M := (WP.V5.DenseCapCount.dense_parameters_positive P (gs i) (ns i) hgi hni).2.2.2.1.le
  have hnomo : 0 < nom := by positivity
  have hQ := (WP.V5.DenseCapCount.pantsScale_positive (gs i) (ns i) hgi hni).le
  have hC₀ := (Analysis.volume_profile_C_pos ((ns i : ℝ) / (gs i : ℝ)) (by positivity)).ne'
  have hdnom : nom ^ 2 = Real.pi ^ 2 * (ns i : ℝ) ^ 2 / (8 * (gs i : ℝ)) := by
    dsimp only [nom]
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have hS : (supercriticalScale P (gs i) (ns i) / nom) ^ 2 =
      (1 - 1 / (ns i : ℝ)) * (4 * Real.pi ^ 2 / profileC ((ns i : ℝ) / (gs i : ℝ))) * M := by
    rw [div_pow,hdnom]
    unfold supercriticalScale
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hQ hM₀)]
    dsimp only [M,pantsScale,physicalP]
    field_simp [Real.pi_ne_zero,hg₀.ne',hn₀.ne',hC₀]
    ring
  have hnon : 0 ≤ supercriticalScale P (gs i) (ns i) / nom := by
    unfold supercriticalScale physicalP
    positivity
  change Real.sqrt ((1 - 1 / (ns i : ℝ)) * (4 * Real.pi ^ 2 / profileC ((ns i : ℝ) / (gs i : ℝ))) * M) = _
  rw [← hS, Real.sqrt_sq hnon]

/-- The genus-indexed form of the original sparse spectral normalization. -/
theorem supercritical_scale_sublinear (P : PsiTheory) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g : ℕ => (n g : ℝ) / g) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => supercriticalScale P g (n g) /
      (Real.pi * (n g : ℝ) / (2 * Real.sqrt (2 * (g : ℝ))))) atTop (𝓝 1) :=
  supercritical_scale_sublinear_arbitrary_genus P id n tendsto_id hn hd

end WP.V5.DenseGeometry
