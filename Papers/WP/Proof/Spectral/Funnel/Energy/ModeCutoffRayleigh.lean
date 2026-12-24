import Papers.WP.Proof.Spectral.Funnel.Energy.ModeCutoffCommutator
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMassDecay

/-! The exact annular Rayleigh correction of the actual radial cutoff.
Integration by parts removes the term containing the radial derivative of
the eigenmode, leaving only the square of the cutoff derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

private theorem norm_sq_derivative (v : ℝ → ℂ) (hv : Differentiable ℝ v) (x : ℝ) :
    HasDerivAt (fun y => ‖v y‖ ^ 2)
      (2 * ((v x).re * (deriv v x).re + (v x).im * (deriv v x).im)) x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
  have h := (hr.pow 2).add (hi.pow 2)
  have he : (fun y => ‖v y‖ ^ 2) = fun y => (v y).re ^ 2 + (v y).im ^ 2 := by
    funext y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  change HasDerivAt (fun y => (v y).re ^ 2 + (v y).im ^ 2) _ _ at h
  rw [← he] at h
  convert h using 1
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

/-- The radial cutoff contributes exactly the integral of the squared
cutoff derivative, even for complex modes. -/
theorem radial_cutoff_commutator_quadratic
    (v : ℝ → ℂ) (hv : ContDiff ℝ 2 v) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (a b : ℝ) (hχa : deriv χ a = 0) (hχb : deriv χ b = 0) :
    (∫ r in a..b, (conj (χ r • v r) *
      (-deriv (deriv χ) r • v r - (2 * deriv χ r) • deriv v r)).re) =
      ∫ r in a..b, deriv χ r ^ 2 * ‖v r‖ ^ 2 := by
  have hvD : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hχD : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hv hχ
  have hv'D : Differentiable ℝ (deriv v) := hv.2.2.differentiable (by norm_num)
  have hχ'D : Differentiable ℝ (deriv χ) := hχ.2.2.differentiable (by norm_num)
  let J (x : ℝ) := (conj (χ x • v x) *
    (-deriv (deriv χ) x • v x - (2 * deriv χ x) • deriv v x)).re
  let Q (x : ℝ) := deriv χ x ^ 2 * ‖v x‖ ^ 2
  let G (x : ℝ) := χ x * deriv χ x * ‖v x‖ ^ 2
  have hG (x : ℝ) : HasDerivAt G (Q x - J x) x := by
    have h := (((hχD x).hasDerivAt.mul (hχ'D x).hasDerivAt).mul (norm_sq_derivative v hvD x))
    change HasDerivAt G _ x at h
    convert h using 1
    simp only [Q, J, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.mul_apply]
    ring
  have hJ : Continuous J := by
    have hχC := hχD.continuous
    have hχ'C := hχ'D.continuous
    have hχ''C := (hχ.2.2 : ContDiff ℝ 1 (deriv χ)).continuous_deriv (by norm_num)
    have hvC := hvD.continuous
    have hv'C := hv'D.continuous
    dsimp only [J]
    fun_prop
  have hQ : Continuous Q := (hχ'D.continuous.pow 2).mul (hvD.continuous.norm.pow 2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun x _ => hG x) ((hQ.sub hJ).intervalIntegrable a b)
  simp only [G, hχa, hχb, mul_zero, zero_mul, sub_zero] at hFTC
  rw [intervalIntegral.integral_sub (hQ.intervalIntegrable a b) (hJ.intervalIntegrable a b)] at hFTC
  exact (sub_eq_zero.mp hFTC).symm

/-- The exact numerator correction for one genuine Fourier mode of the
original eigensection, with the actual conjugated differential expression. -/
theorem actual_mode_cutoff_rayleigh
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (m : ℤ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (a c : ℝ) (hχa : deriv χ a = 0) (hχc : deriv χ c = 0) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    let q (x : ℝ) := k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
    let bCut := fun x => χ x • b x
    (∫ r in a..c, (conj (bCut r) * (-deriv (deriv bCut) r + q r • bCut r)).re) =
      ∫ r in a..c, deriv χ r ^ 2 * ‖b r‖ ^ 2 := by
  dsimp only
  simp_rw [actual_mode_cutoff_commutator Γ u k hu γ hγ χ hχ m]
  let s := translationLength (γ : SL(2, ℝ))
  have hs := translationLength_pos _ hγ
  exact radial_cutoff_commutator_quadratic _
    (conjugated_mode_contDiff_two s hs _
      (actual_fermi_pullback_contDiff Γ u _ hu (conjugator γ hγ) s hs) m)
    χ hχ a c hχa hχc

/-- The actual Rayleigh correction over the original annulus has the
sharp-order numerator bound of (K.16), summing every integer mode.
The quotient energy of the cut function is a separate operator step. -/
theorem actual_cutoff_rayleigh_mode_sum
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R l C : ℝ) (hR : 0 ≤ R) (hl : 0 < l)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hχR : deriv χ R = 0) (hχEnd : deriv χ (R+l) = 0)
    (hGrad : ∀ r ∈ Icc R (R+l), |deriv χ r| ≤ C / l)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b (m : ℤ) := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    let q (m : ℤ) (x : ℝ) :=
      k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
    let bc (m : ℤ) (x : ℝ) := χ x • b m x
    let E (m : ℤ) := ∫ r in R..(R+l),
      (conj (bc m r) * (-deriv (deriv (bc m)) r + q m r • bc m r)).re
    Summable E ∧ (∑' m : ℤ, E m) ≤
      (C / l) ^ 2 * Real.exp (-2 * k * R) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b (m : ℤ) := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
  let D (m : ℤ) (r : ℝ) := ‖b m r‖ ^ 2
  let q (m : ℤ) (x : ℝ) :=
    k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
  let bc (m : ℤ) (x : ℝ) := χ x • b m x
  let E (m : ℤ) := ∫ r in R..(R+l),
    (conj (bc m r) * (-deriv (deriv (bc m)) r + q m r • bc m r)).re
  let W (r : ℝ) := s * Real.cosh r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let B := (C / l) ^ 2 * Real.exp (-2 * k * R) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ
  have hRadd : R ≤ R+l := by linarith
  have hs := translationLength_pos _ hγ
  have hv := actual_fermi_pullback_contDiff Γ u _ hu (conjugator γ hγ) s hs
  have hinjR : InjOn (OrbitSurface.projection Γ) (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1)) :=
    hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi hR) (Subset.refl _)))
  have hMass (m : ℤ) : IntegrableOn (D m) (Ioi R) :=
    actual_mode_halfLine_L2_of_injective_cell Γ u _ hu γ hγ m R hinjR
  have hCorrection (m : ℤ) : E m = ∫ r in R..(R+l), deriv χ r ^ 2 * D m r :=
    actual_mode_cutoff_rayleigh Γ u k hu γ hγ m χ hχ R (R+l) hχR hχEnd
  have hNonneg (m : ℤ) : 0 ≤ E m := by
    rw [hCorrection]
    exact intervalIntegral.integral_nonneg hRadd
      (fun r _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDW (r : ℝ) : HasSum (fun m => D m r) (W r) :=
    conjugated_angular_mass_parseval s hs v hv.continuous r
  have hMeasure := actual_Fermi_cell_square_mass Γ u _ hu γ hγ R hinjR
  have hWint : IntegrableOn W (Ioi R) := by
    have h := hMeasure.1.integral_prod_left
    simp_rw [integral_const_mul] at h
    exact h
  have hWeq : (∫ r in Ioi R, W r) =
      ∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))),
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [← hMeasure.2, integral_prod _ hMeasure.1]
    simp_rw [integral_const_mul]
    rfl
  have hEnergy := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 R hR hinj
  dsimp only at hEnergy
  rw [zero_add, ← hWeq] at hEnergy
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  have hUpper (m : ℤ) : E m ≤ (C / l) ^ 2 * ∫ r in Ioi R, D m r := by
    have hm : Continuous (D m) := ((conjugated_mode_contDiff_two s hs v hv m).continuous.norm.pow 2)
    rw [hCorrection]
    have hI : (∫ r in R..(R+l), deriv χ r ^ 2 * D m r) ≤
        ∫ r in R..(R+l), (C / l) ^ 2 * D m r := by
      apply intervalIntegral.integral_mono_on hRadd (((hχ'.pow 2).mul hm).intervalIntegrable R (R+l))
        ((continuous_const.mul hm).intervalIntegrable R (R+l))
      intro r hr
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change deriv χ r ^ 2 ≤ (C / l) ^ 2
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hGrad r hr) 2
      simpa only [sq_abs] using hp
    rw [intervalIntegral.integral_const_mul] at hI
    apply hI.trans
    rw [intervalIntegral.integral_of_le hRadd]
    exact mul_le_mul_of_nonneg_left (integral_mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) (Eventually.of_forall fun _ => sq_nonneg _)
      (hMass m)) (sq_nonneg _)
  have hFin (F : Finset ℤ) : ∑ m ∈ F, E m ≤ B := by
    have hInt (m : ℤ) (_ : m ∈ F) : IntegrableOn (D m) (Ioi R) := hMass m
    have hIntFin : IntegrableOn (fun r => ∑ m ∈ F, D m r) (Ioi R) :=
      integrable_finsetSum F hInt
    have hBound (r : ℝ) : ∑ m ∈ F, D m r ≤ W r :=
      (hDW r).tsum_eq ▸ (hDW r).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hi := integral_mono hIntFin hWint hBound
    calc
      _ ≤ ∑ m ∈ F, (C / l) ^ 2 * ∫ r in Ioi R, D m r := Finset.sum_le_sum (fun m _ => hUpper m)
      _ = (C / l) ^ 2 * ∫ r in Ioi R, ∑ m ∈ F, D m r := by
        rw [← Finset.mul_sum, integral_finsetSum F hInt]
      _ ≤ (C / l) ^ 2 * ∫ r in Ioi R, W r := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      _ ≤ B := by
        dsimp only [B]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)
  exact ⟨summable_of_sum_le hNonneg hFin, Real.tsum_le_of_sum_le hNonneg hFin⟩

end WP.V5.Spectral.FunnelModes
