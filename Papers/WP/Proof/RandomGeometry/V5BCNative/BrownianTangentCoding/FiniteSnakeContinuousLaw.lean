import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeGaussianIncrements
import Vendor.StandardWiener.BrownianMotion.Continuity.KolmogorovChentsov
import Vendor.StandardWiener.BrownianMotion.Gaussian.Moment

/-! The continuous Gaussian label law on the original duration interval
for a fixed nonnegative Hölder lifetime. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

theorem variance_le_holder_lifetime {T : ℝ} {K : ℝ≥0} {e : C(ℝ, ℝ)}
    (he : HolderOnWith K (1 / 8) e (Icc 0 T)) (s t : Icc 0 T) :
    ((e s + e t - 2 * finiteLifetimeCovariance e s t).toNNReal : ℝ≥0∞) ≤
      (2 * K : ℝ≥0) * edist s t ^ (1 / 8 : ℝ) := by
  have hCompact : IsCompact (e '' uIcc (s : ℝ) (t : ℝ)) := isCompact_uIcc.image e.continuous
  obtain ⟨u, hu, hMin⟩ := hCompact.sInf_mem (nonempty_uIcc.image e)
  have hInf : finiteLifetimeCovariance e s t = e u := hMin.symm
  have huT : u ∈ Icc 0 T := uIcc_subset_Icc s.property t.property hu
  have hs : e u ≤ e s := by
    rw [← hInf]
    exact csInf_le hCompact.bddBelow ⟨s, left_mem_uIcc, rfl⟩
  have ht : e u ≤ e t := by
    rw [← hInf]
    exact csInf_le hCompact.bddBelow ⟨t, right_mem_uIcc, rfl⟩
  have hds : edist (s : ℝ) u ≤ edist s t := by
    simpa only [edist_dist, Subtype.dist_eq] using ENNReal.ofReal_le_ofReal (Real.dist_left_le_of_mem_uIcc hu)
  have hdt : edist (t : ℝ) u ≤ edist s t := by
    rw [edist_comm (t : ℝ) u]
    simpa only [edist_dist, Subtype.dist_eq] using ENNReal.ofReal_le_ofReal (Real.dist_right_le_of_mem_uIcc hu)
  have h₁ := he.edist_le_of_le s.property huT hds
  have h₂ := he.edist_le_of_le t.property huT hdt
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs)] at h₁
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at h₂
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h₁ h₂ ⊢
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith only [hInf, hs, ht]), hInf,
    show e s + e t - 2 * e u = (e s - e u) + (e t - e u) by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
    ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, add_mul]
  exact add_le_add h₁ h₂

theorem gaussian_moment32 (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal |x| ^ 32 ∂gaussianReal 0 v =
      (Nat.doubleFactorial 31 : ℝ≥0∞) * (v : ℝ≥0∞) ^ 16 := by
  simp_rw [← fun x : ℝ => ENNReal.ofReal_pow (n := 32) (abs_nonneg x)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [show (32 : ℕ) = 2 * 16 from rfl, pow_two_mul_abs]
    rw [← centralMoment_of_integral_id_eq_zero _ (by simp), ← NNReal.sq_sqrt v,
      centralMoment_fun_two_mul_gaussianReal]
    rw [ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg _) _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [ENNReal.ofReal_natCast, ← pow_mul, mul_comm]
  · simp_rw [← Real.norm_eq_abs]
    exact (IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top 32)).integrable_norm_pow'
  · exact ae_of_all _ fun _ => by positivity

private theorem finiteSnake_kolmogorov {T : ℝ} (hT : 0 ≤ T) (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) {K : ℝ≥0} (hHolder : HolderOnWith K (1 / 8) e (Icc 0 T)) :
    IsAEKolmogorovProcess (fun (t : ℝ≥0) (z : Icc 0 T → ℝ) ↦ z (projIcc 0 T hT t))
      (finiteSnakeGaussianCoordinateLaw hT e he).toMeasure 32 2
      ((Nat.doubleFactorial 31 : ℝ≥0) * (2 * K) ^ 16) := by
  apply IsKolmogorovProcess.IsAEKolmogorovProcess
  refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
  · rw [← BorelSpace.measurable_eq]
    fun_prop
  · let a := projIcc 0 T hT (s : ℝ)
    let b := projIcc 0 T hT (t : ℝ)
    let v := (e a + e b - 2 * finiteLifetimeCovariance e a b).toNNReal
    simp only [ENNReal.rpow_ofNat, edist_dist, Real.dist_eq]
    change (∫⁻ z, (fun x : ℝ => ENNReal.ofReal |x| ^ 32) (z a - z b)
        ∂(finiteSnakeGaussianCoordinateLaw hT e he).toMeasure) ≤ _
    rw [(hasLaw_sub_finiteSnakeGaussianCoordinateLaw hT e he a b).lintegral_comp
      (f := fun x : ℝ => ENNReal.ofReal |x| ^ 32) (by fun_prop), gaussian_moment32]
    have hTime : edist a b ≤ edist s t := by
      simpa only [a, b, ENNReal.coe_one, one_mul, NNReal.isometry_coe.edist_eq] using
        (LipschitzWith.projIcc hT).edist_le_mul (s : ℝ) (t : ℝ)
    have hV : (v : ℝ≥0∞) ≤ (2 * K : ℝ≥0) * edist s t ^ (1 / 8 : ℝ) :=
      (variance_le_holder_lifetime hHolder a b).trans (by gcongr)
    calc
      _ ≤ (Nat.doubleFactorial 31 : ℝ≥0∞) *
          ((2 * K : ℝ≥0) * edist s t ^ (1 / 8 : ℝ)) ^ 16 := by gcongr
      _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_ofNat (edist s t ^ (1 / 8 : ℝ)), ← ENNReal.rpow_mul,
          show (1 / 8 : ℝ) * 16 = 2 by norm_num,
          ENNReal.rpow_ofNat, edist_dist]
        push_cast
        ring

/-- For a fixed Hölder lifetime, the original finite-marginal label laws
are all realized by one probability on continuous duration-interval paths. -/
theorem exists_continuous_finiteSnakeGaussianLaw {T : ℝ} (hT : 0 ≤ T) (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) {K : ℝ≥0} (hHolder : HolderOnWith K (1 / 8) e (Icc 0 T)) :
    ∃ ν : ProbabilityMeasure C(Icc 0 T, ℝ), ∀ J : Finset (Icc 0 T),
      HasLaw (fun (z : C(Icc 0 T, ℝ)) ↦ J.restrict z)
        (finiteSnakeGaussianFamily e J) ν.toMeasure := by
  let _ : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B, hMeas, hMod, hHolderB⟩ := exists_modification_holder'
    isCoverWithBoundedCoveringNumber_Ico_nnreal (finiteSnake_kolmogorov hT e he hHolder)
    isCoverWithBoundedCoveringNumber_Ico_nnreal.c_ne_top zero_lt_one (by norm_num)
  have hContinuous (z : Icc 0 T → ℝ) : Continuous (B · z) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨U, hU, hLocal⟩ := hHolderB z t
    obtain ⟨C, hC⟩ := hLocal (1 / 64) (by norm_num) (by norm_num)
    exact (hC.continuousOn (by norm_num)).continuousAt hU
  let path (z : Icc 0 T → ℝ) : C(Icc 0 T, ℝ) :=
    ⟨fun r => B (r : ℝ).toNNReal z,
      (hContinuous z).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hPath : Measurable path :=
    ContinuousMap.measurable_iff_eval.mpr fun r => hMeas (r : ℝ).toNNReal
  refine ⟨ProbabilityMeasure.map (finiteSnakeGaussianCoordinateLaw hT e he) path, fun J => ?_⟩
  let restrict (z : C(Icc 0 T, ℝ)) : J → ℝ := fun t => z t.val
  have hRestrict : Measurable restrict := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval _
  refine ⟨hRestrict.aemeasurable, ?_⟩
  change ((finiteSnakeGaussianCoordinateLaw hT e he).toMeasure.map path).map restrict = _
  rw [Measure.map_map hRestrict hPath]
  refine (Measure.map_congr ?_).trans (finiteSnakeGaussianCoordinateLaw_restrict hT e he J).map_eq
  have hEach (t : J) : ∀ᵐ z ∂(finiteSnakeGaussianCoordinateLaw hT e he).toMeasure,
      B (t.val : ℝ).toNNReal z = z t.val := by
    have h := hMod (t.val : ℝ).toNNReal
    rwa [Real.coe_toNNReal _ t.val.property.1, projIcc_of_mem hT t.val.property] at h
  filter_upwards [ae_all_iff.2 hEach] with z hz
  exact funext hz

end WP.V5.Brownian.TangentCoding
