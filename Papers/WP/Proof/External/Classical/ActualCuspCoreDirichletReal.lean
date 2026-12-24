import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletLevels
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeChain
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLipschitz
import Papers.WP.Proof.Spectral.Cheeger.ActualLipschitzSlopeEnergy
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichlet

/-! Sharp Cheeger factor for real compact-interior smooth tests on the original surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory WP.Analysis.MetricRelaxation
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.DenseCuspZero
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups

section Scalar

variable {X : Type*} [MeasurableSpace X]

-- The homogeneous Cauchy–Schwarz step of RelativeGeodesicLayerCake, independent of medians.
private theorem core_squared_mass_le_energy (μ : Measure X)
    {a d : X → ℝ≥0∞} (ha : AEMeasurable a μ) (hd : AEMeasurable d μ)
    (h : ℝ≥0∞) (hM : (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≠ ⊤)
    (hL1 : h * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≤ 2 * (∫⁻ x, a x * d x ∂μ)) :
    h ^ (2 : ℕ) / 4 * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≤ ∫⁻ x, d x ^ (2 : ℕ) ∂μ := by
  let M := ∫⁻ x, a x ^ (2 : ℕ) ∂μ
  let E := ∫⁻ x, d x ^ (2 : ℕ) ∂μ
  by_cases hM₀ : M = 0
  · change h ^ (2 : ℕ) / 4 * M ≤ E
    simp [hM₀]
  have h₂ (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast x 2
  have hroot (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← h₂, ← ENNReal.rpow_mul]
    norm_num
  have hCS : (∫⁻ x, a x * d x ∂μ) ≤ M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, h₂, M, E] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hd
  have hsq : (h ^ (2 : ℕ) * M) * M ≤ (4 * E) * M := by
    have hbound : h * M ≤ 2 * (M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) :=
      hL1.trans (mul_le_mul_of_nonneg_left hCS zero_le)
    calc
      (h ^ (2 : ℕ) * M) * M = (h * M) ^ (2 : ℕ) := by rw [mul_pow, pow_two M, mul_assoc]
      _ ≤ (2 * (M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ))) ^ (2 : ℕ) :=
        pow_le_pow_left' hbound 2
      _ = (4 * E) * M := by rw [mul_pow, mul_pow, hroot, hroot, mul_comm M, ← mul_assoc]; norm_num
  have hscale : h ^ (2 : ℕ) * M ≤ 4 * E := by
    calc
      h ^ (2 : ℕ) * M = ((h ^ (2 : ℕ) * M) * M) * M⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hM₀ hM, mul_one]
      _ ≤ ((4 * E) * M) * M⁻¹ := mul_le_mul_of_nonneg_right hsq zero_le
      _ = 4 * E := by rw [mul_assoc, ENNReal.mul_inv_cancel hM₀ hM, mul_one]
  change h ^ (2 : ℕ) / 4 * M ≤ E
  rw [div_eq_mul_inv, mul_right_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    (by simpa only [mul_comm E] using hscale)

end Scalar

private theorem core_localSlope_sq {X : Type*} [MetricSpace X]
    {f : X → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) (x : X) :
    localSlope (fun y => f y ^ 2) x ≤
      2 * (ENNReal.ofReal |f x| * localSlope f x) := by
  have hAbs : LipschitzWith K (fun y => |f y|) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := hLip.dist_le_mul a b
    rw [Real.dist_eq] at h ⊢
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans h
  have hle : localSlope (fun y => |f y|) x ≤ localSlope f x := by
    unfold localSlope
    apply iInf_mono
    intro r
    apply iSup_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) dist_nonneg
  have hp := localSlope_posPart_sq_le hAbs 0 x
  simp only [sub_zero, (fun t : ℝ => max_eq_left (abs_nonneg t)), sq_abs] at hp
  rw [← mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hle zero_le)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "ν" => OrbitSurface.area Δ
local notation "U" => ActualPDE.upperHalfPlaneSet

private theorem core_real_lip {f : OrbitSurface Δ → ℝ}
    (hc : HasCompactSupport f)
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ))) U) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hc' : HasCompactSupport (fun x => (f x : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨K, hK⟩ := orbitSurface_lipschitz_of_contDiffOn_compactSupport Δ
    (h.of_le (by simp)) hc'
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hK.dist_le_mul a b

include hf in
/-- Real Dirichlet tests, with the original weak energy of their zero extension. -/
theorem core_dirichlet_real (M : Set (OrbitSurface Δ)) (f : OrbitSurface Δ → ℝ)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior M)
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ))) U) :
    originalCoreDirichletCheeger Δ M ^ 2 / 4 * (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) ≤
      weakEnergy Δ (fun x => (f x : ℂ)) := by
  obtain ⟨K, hK⟩ := core_real_lip Δ hc h
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (ActualPDE.zeroExtendedLift Δ (fun x => ((f x ^ 2 : ℝ) : ℂ))) U := by
    have he : ActualPDE.zeroExtendedLift Δ (fun x => ((f x ^ 2 : ℝ) : ℂ)) =
        fun x => ActualPDE.zeroExtendedLift Δ (fun y => (f y : ℂ)) x ^ 2 := by
      funext x
      by_cases hx : 0 < x.im <;> simp [ActualPDE.zeroExtendedLift, hx]
    rw [he]
    exact h.pow 2
  obtain ⟨L, hL⟩ := core_real_lip Δ
    (hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) hsq
  have hss : tsupport (fun x => f x ^ 2) ⊆ interior M :=
    (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) f).trans hs
  have h1 := core_dirichlet_l1 Δ hf UpperHalfPlane.I M (fun x => f x ^ 2)
    hL (fun _ => sq_nonneg _) hss hsq
  let a := fun x => ENNReal.ofReal |f x|
  have ha : Measurable a := hK.continuous.abs.measurable.ennreal_ofReal
  have hd := measurable_localSlope_of_continuous f hK.continuous
  have heq : (fun x => ENNReal.ofReal (f x ^ 2)) = (fun x => a x ^ 2) := by
    funext x
    exact (congrArg ENNReal.ofReal (sq_abs (f x))).symm.trans
      (ENNReal.ofReal_pow (abs_nonneg _) _)
  have hfin : (∫⁻ x, a x ^ (2 : ℕ) ∂ν) ≠ ⊤ := by
    have hcomp : HasCompactSupport (fun x => (f x : ℂ)) :=
      hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hcont : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hK.continuous
    have hm := l2_square_mass_eq ν
      (hcont.memLp_of_hasCompactSupport (p := 2) hcomp)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm
    rw [← heq, hm]
    exact ENNReal.ofReal_ne_top
  rw [heq, ← actual_lintegral_localSlope_sq_eq_weakEnergy Δ hf hK]
  apply core_squared_mass_le_energy ν ha.aemeasurable hd.aemeasurable _ hfin
  rw [heq] at h1
  refine h1.trans ?_
  rw [← lintegral_const_mul (f := fun x => a x * localSlope f x) 2 (ha.mul hd)]
  exact lintegral_mono (core_localSlope_sq hK)

end WP.Spectral.RelativeGeodesic
