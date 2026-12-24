import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderRadialCompression
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PeriodicCylinderSmoothing
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.ComplexL2Mollification
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.LocalWeakKernelGradient
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Simultaneous approximation of the function and both weak derivatives on a contracted cell. -/

noncomputable section
set_option autoImplicit false

open Function Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem eLpNorm_two_le_of_squared_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∫ p, ‖f p‖ ^ 2 ∂μ) ≤ ε ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal ε := by
  rw [← ofReal_lpNorm hf]
  apply ENNReal.ofReal_le_ofReal
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hε]
  exact Real.sqrt_le_sqrt h

theorem exists_periodic_smooth_cylinder_approximation_at_compression {lo hi : ℝ} (h : lo < hi)
    {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1) {f gx gy : Plane → ℂ}
    (hf : WeakGradientOn (openCylinder lo hi) f gx gy)
    (hp : cylinderPeriodic f) (hpx : cylinderPeriodic gx) (hpy : cylinderPeriodic gy)
    (hfL : MemLp f 2 (cylinderMeasure lo hi))
    (hxL : MemLp gx 2 (cylinderMeasure lo hi)) (hyL : MemLp gy 2 (cylinderMeasure lo hi))
    {ε : ℝ} (hε : 0 < ε) :
    let A := cylinderRadialCompression ((lo + hi) / 2) s
    let μ := cylinderMeasure lo hi
    ∃ v : Plane → ℂ, ContDiff ℝ 1 v ∧ cylinderPeriodic v ∧
      eLpNorm (v - f ∘ A) 2 μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (cylinderDX v - s • (gx ∘ A)) 2 μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (cylinderDY v - gy ∘ A) 2 μ ≤ ENNReal.ofReal ε := by
  let c := (lo + hi) / 2
  let A := cylinderRadialCompression c s
  let μ := cylinderMeasure lo hi
  have hc : c ∈ Ioo lo hi := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hs₀ : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hsC : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  let m := (1 - s) * ((hi - lo) / 2)
  have hm : 0 < m := mul_pos (sub_pos.mpr hs.2) (half_pos (sub_pos.mpr h))
  let R := min (m / 2) (1 / 8)
  let ρ := R / 2
  have hR : 0 < R := lt_min (half_pos hm) (by norm_num)
  have hρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hRm : R < m := (min_le_left _ _).trans_lt (half_lt_self hm)
  have hRangle : R ≤ (1 / 8 : ℝ) := min_le_right _ _
  have hρangle : ρ ≤ (1 / 4 : ℝ) := by linarith only [hρR, hRangle]
  let Ω : Set Plane := Ioo lo hi ×ˢ Ioo (-1 : ℝ) 2
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hWeak : WeakGradientOn Ω f gx gy := weakGradientOn_mono (fun _ hp => hp.1) hf
  have hBall (p : Plane) (hp : p ∈ cylinderCell lo hi) : Metric.closedBall (A p) R ⊆ Ω := by
    intro q hq
    have hqN : ‖q - A p‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
    have hq₁ : |q.1 - (A p).1| ≤ R := (norm_fst_le (q - A p)).trans hqN
    have hq₂ : |q.2 - p.2| ≤ R := (norm_snd_le (q - A p)).trans hqN
    have hmin : lo + m ≤ (A p).1 := by
      change lo + (1 - s) * ((hi - lo) / 2) ≤ s * p.1 + (1 - s) * ((lo + hi) / 2)
      nlinarith only [mul_nonneg hs₀.le (sub_nonneg.mpr hp.1.1.le)]
    have hmax : (A p).1 ≤ hi - m := by
      change s * p.1 + (1 - s) * ((lo + hi) / 2) ≤ hi - (1 - s) * ((hi - lo) / 2)
      nlinarith only [mul_nonneg hs₀.le (sub_nonneg.mpr hp.1.2.le)]
    obtain ⟨hL, hH⟩ := abs_le.mp hq₁
    obtain ⟨hYL, hYH⟩ := abs_le.mp hq₂
    exact ⟨⟨by linarith only [hL, hmin, hRm], by linarith only [hH, hmax, hRm]⟩,
      ⟨by linarith only [hYL, hp.2.1, hRangle], by linarith only [hYH, hp.2.2, hRangle]⟩⟩
  let extract (u : Plane → ℂ) := cylinderSmoothingExtension lo hi u
  have hextract (u : Plane → ℂ) : EqOn (extract u) u Ω := by
    intro p hp
    exact indicator_of_mem (show p ∈ cylinderSmoothingRectangle lo hi from
      ⟨hp.1, ⟨hp.2.1.le, hp.2.2.le⟩⟩) _
  let family : Option Bool → Plane → ℂ
    | none => extract f
    | some false => extract gx
    | some true => extract gy
  have hL : ∀ i, MemLp (family i) 2 volume := by
    rintro (_ | (_ | _))
    · exact memLp_cylinderSmoothingExtension hp hfL
    · exact memLp_cylinderSmoothingExtension hpx hxL
    · exact memLp_cylinderSmoothingExtension hpy hyL
  obtain ⟨k, hk, hkc, hks, hApprox⟩ := exists_complexKernelSmooth_sq_approximation family hL
    (sq_pos_of_pos (half_pos hε)) hρ
  have hSupport : support k ⊆ Metric.ball 0 ρ := (subset_tsupport k).trans hks
  let W := kernelSmooth k (extract f)
  let P := periodizeCylinderSmoothing W
  let v := P ∘ A
  have hSeam := cylinderSmoothingExtension_seam (lo := lo) (hi := hi) hp
    (hSupport.trans (Metric.ball_subset_ball hρangle))
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := by
    have : (volume : Measure Plane).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    rw [show W = kernelSmooth k (extract f) from rfl, kernelSmooth, ← convolution_flip]
    exact hkc.contDiff_convolution_right _ ((hL none).locallyIntegrable (by norm_num)) hk
  have hP : ContDiff ℝ 1 P := (contDiff_periodizeCylinderSmoothing hW hSeam).of_le (by simp)
  have hvc : ContDiff ℝ 1 v := hP.comp (contDiff_cylinderRadialCompression c s 1)
  have hvp : cylinderPeriodic v := fun r θ =>
    periodizeCylinderSmoothing_periodic W _ θ
  let Vx := kernelSmooth k (extract gx)
  let Vy := kernelSmooth k (extract gy)
  have hPoint (p : Plane) (hp : p ∈ cylinderCell lo hi) :
      v p = W (A p) ∧ cylinderDX v p = s • Vx (A p) ∧ cylinderDY v p = Vy (A p) := by
    have hOp : IsOpen {q : Plane | q.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)} :=
      isOpen_Ioo.preimage continuous_snd
    have hAp : A p ∈ {q : Plane | q.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)} := by
      change p.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)
      exact ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩
    have hEq : P =ᶠ[𝓝 (A p)] W := by
      filter_upwards [hOp.mem_nhds hAp] with q hq
      exact periodizeCylinderSmoothing_eq hSeam q.1 q.2 hq
    have hCom := ((hP.differentiable one_ne_zero (A p)).hasFDerivAt.comp p
      (hasFDerivAt_cylinderRadialCompression c s p)).fderiv
    obtain ⟨hDX, hDY⟩ := kernelSmooth_local_weakGradient hΩ hWeak hk hkc hρ hρR
      (hBall p hp) hSupport (hextract f) (hextract gx) (hextract gy)
    refine ⟨hEq.eq_of_nhds, ?_, ?_⟩
    · rw [cylinderDX, hCom, ContinuousLinearMap.comp_apply, hEq.fderiv_eq]
      rw [show ((s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) = s • ((1, 0) : Plane) by simp,
        map_smul, hDX]
    · rw [cylinderDY, hCom, ContinuousLinearMap.comp_apply, hEq.fderiv_eq]
      rw [show ((s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) = ((0, 1) : Plane) by simp]
      exact hDY
  have hErr (i : Option Bool) :
      eLpNorm ((kernelSmooth k (family i) - family i) ∘ A) 2 μ ≤ ENNReal.ofReal ε := by
    let E := kernelSmooth k (family i) - family i
    have hE := (hApprox i).1.sub (hL i)
    have hSmall : eLpNorm E 2 volume ≤ ENNReal.ofReal (ε / 2) :=
      eLpNorm_two_le_of_squared_error hE (half_pos hε).le (hApprox i).2.le
    have hEμ := hE.mono_measure (Measure.restrict_le_self (μ := volume) (s := cylinderCell lo hi))
    calc
      eLpNorm (E ∘ A) 2 μ ≤ 2 * eLpNorm E 2 μ := eLpNorm_cylinderRadialCompression_le hc hsC hEμ
      _ ≤ 2 * ENNReal.ofReal (ε / 2) := by
        exact mul_le_mul_right ((eLpNorm_mono_measure E Measure.restrict_le_self).trans hSmall) 2
      _ = ENNReal.ofReal ε := by
        rw [← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hEqOn (p : Plane) (hp : p ∈ cylinderCell lo hi) (u : Plane → ℂ) : extract u (A p) = u (A p) :=
    hextract u (hBall p hp (Metric.mem_closedBall_self hR.le))
  refine ⟨v, hvc, hvp, ?_, ?_, ?_⟩
  · have hEq : v - f ∘ A =ᵐ[μ] (W - extract f) ∘ A := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
      simp only [Function.comp_apply, Pi.sub_apply, (hPoint p hp).1, hEqOn p hp f]
    rw [eLpNorm_congr_ae hEq]
    exact hErr none
  · have hEq : cylinderDX v - s • (gx ∘ A) =ᵐ[μ] s • ((Vx - extract gx) ∘ A) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
      simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, (hPoint p hp).2.1,
        hEqOn p hp gx, smul_sub]
    rw [eLpNorm_congr_ae hEq]
    refine (eLpNorm_const_smul_le (c := s)).trans ?_
    have hsNorm : ‖s‖ₑ ≤ (1 : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one, Real.norm_of_nonneg hs₀.le]
      exact ENNReal.ofReal_le_ofReal hs.2.le
    exact (mul_le_mul_left hsNorm _).trans (by simpa only [one_mul] using hErr (some false))
  · have hEq : cylinderDY v - gy ∘ A =ᵐ[μ] (Vy - extract gy) ∘ A := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
      simp only [Function.comp_apply, Pi.sub_apply, (hPoint p hp).2.2, hEqOn p hp gy]
    rw [eLpNorm_congr_ae hEq]
    exact hErr (some true)

end WP.V5.Stage1.FermiCollar
