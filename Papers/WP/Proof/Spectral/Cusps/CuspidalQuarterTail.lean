import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspEigenvalue

/-! The integral of an actual cuspidal representative on the original
quarter-area cusp in (14.15). The height exhaustion uses physical annuli. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

namespace WP.V5.Stage1.CuspFourier

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- An arbitrary actual cuspidal L² representative has zero integral
over the entire quarter-area cusp in the same period-one frame. -/
theorem cuspidal_quarter_tail_integral_zero
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hcusp : hf.toLp f ∈ Cusps.cuspidalSubspace C) :
    (∫ x in cuspRegion Γ (Real.arsinh (1/8)) (C.generator j),
      f x ∂ActualPDE.surfaceArea Γ) = 0 := by
  let e := Real.arsinh (1/8)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by norm_num)
  have hHeight : 1 / (2 * Real.sinh e) = 4 := by norm_num [e, Real.sinh_arsinh]
  have hDeep : 1 / (2 * Real.sinh (1/4)) < 4 := by
    have hpos : 0 < Real.sinh (1/4) := Real.sinh_pos_iff.mpr (by norm_num)
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.sinh (1/4))).mpr
    rw [Real.sinh_eq]
    have h₁ := Real.add_one_lt_exp (show (1/4 : ℝ) ≠ 0 by norm_num)
    have h₂ := Real.exp_le_one_iff.mpr (show -(1/4 : ℝ) ≤ 0 by norm_num)
    linarith
  have hDepth : 1 / (2 * Real.sinh (1/4)) < (1/4 : ℝ)⁻¹ := by
    convert hDeep using 1
    norm_num
  have hTail := (hasZeroTailMeans_iff C (1/4) hDepth hf).mp
    (cuspidal_hasZeroTailMeans C (1/4) hDepth hf hcusp) j
  let a (n : ℕ) : ℝ := 4 + ((n : ℝ) + 1)⁻¹
  let b (n : ℕ) : ℝ := 5 + (n : ℝ)
  let B (n : ℕ) := physicalCuspAnnulus Γ (C.scaling j) (a n) (b n)
  have ha (n : ℕ) : 4 < a n := lt_add_of_pos_right _ (by positivity)
  have hAd (n : ℕ) : 1 / (2 * Real.sinh (1/4)) < a n := hDeep.trans (ha n)
  have hM (n : ℕ) : MeasurableSet (B n) :=
    (physical_annulus_measure_dictionary Γ (C.generator j) (atlas_generator_primitive Γ C j)
      (C.scaling j) (atlas_generator_signed_frame Γ C j) (a n) (b n) (hAd n)).1
  have hMono : Monotone B := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hA : a m ≤ a n := by
      dsimp [a]
      gcongr
    have hB : b n ≤ b m := add_le_add_right hnm' _
    apply image_mono (image_mono ?_)
    intro z hz
    exact ⟨hz.1, hA.trans hz.2.1, hz.2.2.trans hB⟩
  have hExhaust : (⋃ n, B n) = cuspRegion Γ e (C.generator j) := by
    have hStrip := projection_image_cuspPeriodStrip Γ (C.generator j) (C.scaling j) 1 e
      one_ne_zero he (atlas_generator_signed_frame Γ C j)
    change _ = OrbitSurface.projection Γ '' displacementRegion (C.generator j) e
    rw [← hStrip]
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hn
      refine ⟨_, ⟨z, ?_, rfl⟩, rfl⟩
      simpa only [horoballStrip, mem_ofPred_eq, abs_one, hHeight] using
        ⟨hz.1, (ha n).trans_le hz.2.1⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : z.re ∈ Ico (0:ℝ) 1 ∧ 4 < z.im := by
        simpa only [horoballStrip, mem_ofPred_eq, abs_one, hHeight] using hz
      obtain ⟨n, hn⟩ := exists_nat_gt (max (z.im - 5) ((z.im - 4)⁻¹))
      have h₁ : z.im - 5 < (n : ℝ) := (le_max_left ..).trans_lt hn
      have h₂ : (z.im - 4)⁻¹ < (n : ℝ) + 1 :=
        (le_max_right ..).trans_lt (hn.trans (lt_add_one _))
      have h₃ : ((n : ℝ) + 1)⁻¹ ≤ z.im - 4 := by
        rw [inv_le_comm₀ (by positivity : 0 < (n : ℝ) + 1) (sub_pos.mpr hz'.2)]
        exact h₂.le
      apply mem_iUnion.mpr
      refine ⟨n, _, ⟨z, ?_, rfl⟩, rfl⟩
      exact ⟨hz'.1, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hZero (n : ℕ) : (∫ x in B n, f x ∂ActualPDE.surfaceArea Γ) = 0 := by
    obtain ⟨hi, hEq⟩ := actual_annulus_fourier_integral Γ C j (a n) (b n) (hAd n) f hf
    rw [hEq, integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    have hle : (volume : Measure ℝ).restrict (Icc (a n) (b n)) ≤
        volume.restrict (Ici (1/4 : ℝ)⁻¹) :=
      Measure.restrict_mono (fun _ hx => (by norm_num : (1/4 : ℝ)⁻¹ = 4).trans_le
        ((ha n).le.trans hx.1)) le_rfl
    filter_upwards [hTail.filter_mono (ae_mono hle)] with y hy
    rw [integral_const_mul, restrict_Ico_eq_restrict_Icc]
    change (↑(1 / y ^ 2 : ℝ) : ℂ) * (∫ x, Cusps.pullback C f j x y ∂Cusps.horocycleMeasure) = 0
    rw [hy, mul_zero]
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨lt_top_iff_ne_top.mpr hArea⟩
  have hInt := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLim := tendsto_setIntegral_of_monotone hM hMono hInt.integrableOn
  rw [hExhaust] at hLim
  simp_rw [hZero] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

end WP.V5.Stage1.CuspFourier
