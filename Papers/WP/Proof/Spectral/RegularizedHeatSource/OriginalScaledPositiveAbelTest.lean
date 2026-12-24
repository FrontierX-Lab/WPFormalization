import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelMultiplierSymbol
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelFourierData

/-! The fixed original nonnegative Abel autocorrelation compressed in
physical length gives a wide, bounded positive spectral window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.MultiplierExistence WP.V5.Spectral.MultiplierProperties

/-- Normalize the compressed ordinary Abel test to have integral one. -/
def originalScaledPositiveAbelTest (b : HuangMultiplier) (R : ℝ) (x : ℝ) : ℝ :=
  R*b.h (R*x)

/-- The compressed transform is evaluated at exactly the divided
frequency, including the complementary complex spectral parameters. -/
theorem original_scaled_abel_transform (b : HuangMultiplier) (R : ℝ) (hR : 0<R) (z : ℂ) :
    (∫ x : ℝ,(originalScaledPositiveAbelTest b R x:ℂ)*Complex.exp (-Complex.I*z*x)) =
      b.f (z/(R:ℂ)) := by
  let F (x : ℝ) := (b.h x:ℂ)*Complex.exp (-Complex.I*(z/(R:ℂ))*(x:ℂ))
  have he (x : ℝ) :
      (originalScaledPositiveAbelTest b R x:ℂ)*Complex.exp (-Complex.I*z*x)=(R:ℂ)*F (R*x) := by
    simp only [originalScaledPositiveAbelTest,Complex.ofReal_mul,F]
    rw [show -Complex.I*(z/(R:ℂ))*((R:ℂ)*(x:ℂ))=-Complex.I*z*x by
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left F R,abs_of_pos (inv_pos.mpr hR),Complex.real_smul,
    Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'),one_mul]
  rfl

/-- Both parts of the nonnegative original shifted-Laplacian spectrum
are covered by a single bounded continuous compressed test multiplier. -/
theorem original_scaled_abel_test_properties
    (b : HuangMultiplier) (R : ℝ) (hR : 1≤R) :
    let g := originalScaledPositiveAbelTest b R
    let q (energy : ℝ) := originalAbelEnergyMultiplier g (max 0 energy)
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ Function.Even g ∧
      (∀ x,0≤g x) ∧ (∀ x>b.L/R,g x=0) ∧ Continuous q ∧
      (∀ energy,0≤q energy ∧ q energy ≤ max 1 b.endpoint) ∧
      (∀ energy≥0,q energy=originalAbelEnergyMultiplier g energy) ∧
      ∀ r : ℝ,q (1/4+r^2)=originalAbelFourierReal b.h (r/R) := by
  intro g q
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul ((multiplier_h_smooth b).comp (contDiff_const.mul contDiff_id))
  have hEven : Function.Even g := by
    intro x
    change R*b.h (R*(-x))=R*b.h (R*x)
    rw [mul_neg,multiplier_h_even b]
  have hPos (x : ℝ) : 0≤g x := mul_nonneg hR₀.le (multiplier_h_nonneg b _)
  have hCut (x : ℝ) (hx : b.L/R<x) : g x=0 := by
    have h := (div_lt_iff₀ hR₀).mp hx
    have hZero : b.h (R*x)=0 := by
      by_contra! hNot
      exact (not_le_of_gt (by simpa only [mul_comm] using h))
        ((b.support_h (show R*x∈Function.support b.h from hNot)).2)
    simp [g,originalScaledPositiveAbelTest,hZero]
  have hCompact : HasCompactSupport g := by
    apply (isCompact_Icc (a := -b.L/R) (b := b.L/R)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    refine ⟨?_,le_of_not_gt (fun h => hx (hCut x h))⟩
    by_contra! h
    have hh : b.L/R< -x := by
      rw [neg_div] at h
      linarith
    exact hx ((hEven x).symm.trans (hCut (-x) hh))
  let A := max 1 b.endpoint
  have hC : Continuous q := (originalAbelEnergyMultiplier_continuous g hSmooth.continuous hCompact).comp
    (continuous_const.max continuous_id)
  have hQ (ell : ℝ) : q ell=(b.f (laplaceParameter (max 0 ell)/(R:ℂ))).re :=
    congrArg Complex.re (original_scaled_abel_transform b R hR₀ (laplaceParameter (max 0 ell)))
  have hBD (ell : ℝ) : 0≤q ell ∧ q ell≤A := by
    let x := max 0 ell
    have hx₀ : 0≤x := le_max_left _ _
    rw [hQ]
    change 0≤(b.f (laplaceParameter x/(R:ℂ))).re ∧ (b.f (laplaceParameter x/(R:ℂ))).re≤A
    by_cases hx : 1/4≤x
    · rw [laplaceParameter_of_ge x hx,←Complex.ofReal_div]
      exact ⟨(real_axis b _).2.1,(real_axis b _).2.2.trans (le_max_left _ _)⟩
    · let τ := Real.sqrt (1/4-x)/R
      have hτ₀ : 0≤τ := by dsimp [τ]; positivity
      have hτ : τ≤1/2 := by
        apply (div_le_iff₀ hR₀).mpr
        have hRoot : Real.sqrt (1/4-x)≤1/2 := Real.sqrt_le_iff.mpr ⟨(by norm_num : 0≤(1/2:ℝ)),by linarith⟩
        linarith
      rw [laplaceParameter_of_le x (le_of_not_ge hx),
        show Complex.I*(Real.sqrt (1/4-x):ℂ)/(R:ℂ)=Complex.I*(τ:ℂ) by
          dsimp [τ]
          rw [Complex.ofReal_div,mul_div_assoc],imaginary_axis,Complex.ofReal_re]
      have hMono : b.imaginaryValue τ≤b.endpoint := by
        unfold HuangMultiplier.imaginaryValue HuangMultiplier.endpoint
        apply integral_mono (integrable_h_cosh b τ) (integrable_h_cosh b (1/2))
        intro u
        exact mul_le_mul_of_nonneg_left (cosh_parameter_le hτ₀ hτ _) (multiplier_h_nonneg b _)
      exact ⟨integral_nonneg (fun u => mul_nonneg (multiplier_h_nonneg b u) ((Real.cosh_pos _).le)),
        hMono.trans (le_max_right _ _)⟩
  refine ⟨hSmooth,hCompact,hEven,hPos,hCut,hC,hBD,fun ell hell => ?_,?_⟩
  · simp only [q,max_eq_right hell]
  · intro r
    have hr : 1/4≤(1/4:ℝ)+r^2 := le_add_of_nonneg_right (sq_nonneg _)
    rw [hQ,max_eq_right (show 0≤(1/4:ℝ)+r^2 by positivity),
      laplaceParameter_of_ge _ hr]
    rw [show (1/4:ℝ)+r^2-1/4=r^2 by ring,Real.sqrt_sq_eq_abs,←Complex.ofReal_div]
    have hEvenFourier : Function.Even (originalAbelFourierReal b.h) := by
      intro x
      unfold originalAbelFourierReal
      congr 1
      rw [←integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [multiplier_h_even b]
      push_cast
      ring
    change originalAbelFourierReal b.h (|r| / R)=originalAbelFourierReal b.h (r/R)
    by_cases hr₀ : 0≤r
    · rw [abs_of_nonneg hr₀]
    · rw [abs_of_neg (lt_of_not_ge hr₀),neg_div,hEvenFourier]

end WP.V5.Stage1.RegularizedHeat
