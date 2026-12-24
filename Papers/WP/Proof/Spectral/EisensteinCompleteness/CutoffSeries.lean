import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave

/-! In the initial region, the remaining compactly cut cusp seed
periodizes to the exact square-integrable Eisenstein remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

def initialRemainingCuspProfile (s : ℂ) (T y : ℝ) : ℂ :=
  (1 - Real.smoothTransition (y - T) : ℝ) • (y : ℂ) ^ s

theorem initialRemainingCuspProfile_norm (s : ℂ) (T y : ℝ) (hy : 0 < y) :
    ‖initialRemainingCuspProfile s T y‖ = (initialRemainingCuspProfile (s.re : ℂ) T y).re := by
  have hα : 0 ≤ 1 - Real.smoothTransition (y - T) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  rw [initialRemainingCuspProfile, norm_smul, Real.norm_of_nonneg hα, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  rw [initialRemainingCuspProfile, Complex.real_smul, ← Complex.ofReal_cpow hy.le]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem measurable_initialRemainingCuspProfile (s : ℂ) (T : ℝ) :
    Measurable (initialRemainingCuspProfile s T) := by
  have hPower : Measurable (fun z : ℂ => z ^ s) := by
    simp only [Complex.cpow_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul_const s))
  unfold initialRemainingCuspProfile
  exact (measurable_const.sub (Real.smoothTransition.continuous.measurable.comp (measurable_id.sub_const T))).smul
    (hPower.comp Complex.measurable_ofReal)

variable (Γ : Subgroup SL(2, ℝ)) (C : Cusps.CuspAtlas Γ)

theorem initial_remaining_cusp_series
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (T : ℝ) (z : ℍ) :
    HasSum (fun q => initialRemainingCuspProfile s T (cuspCosetHeight Γ C j q z))
      (E j s (OrbitSurface.projection Γ z) - originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z)) := by
  obtain ⟨hSum, hEeq⟩ := hE.1 j s hs z
  have hCut : Summable (fun q : CuspCosets Γ C j =>
      incomingCuspRadialProfile s T (cuspCosetHeight Γ C j q z)) := by
    apply hSum.norm.of_norm_bounded
    intro q
    let y := cuspCosetHeight Γ C j q z
    change ‖(Real.smoothTransition (y - T) : ℂ) * (y : ℂ) ^ s‖ ≤ ‖(y : ℂ) ^ s‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hInitial : HasSum (initialEisensteinTerm Γ C j s z) (E j s (OrbitSurface.projection Γ z)) :=
    hEeq.symm ▸ hSum.hasSum
  have hCutSum : HasSum (fun q : CuspCosets Γ C j => incomingCuspRadialProfile s T (cuspCosetHeight Γ C j q z))
      (originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z)) := by
    rw [originalIncomingCuspWave, cuspProfile_projection, cuspProfileUpstairs]
    exact hCut.hasSum
  have hEq (q : CuspCosets Γ C j) :
      initialRemainingCuspProfile s T (cuspCosetHeight Γ C j q z) =
        initialEisensteinTerm Γ C j s z q - incomingCuspRadialProfile s T (cuspCosetHeight Γ C j q z) := by
    let y := cuspCosetHeight Γ C j q z
    change (1 - Real.smoothTransition (y - T) : ℝ) • (y : ℂ) ^ s =
      (y : ℂ) ^ s - (Real.smoothTransition (y - T) : ℂ) * (y : ℂ) ^ s
    rw [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  simpa only [hEq] using hInitial.sub hCutSum

theorem initial_remaining_cusp_series_norm
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (T : ℝ) (z : ℍ) :
    HasSum (fun q => ‖initialRemainingCuspProfile s T (cuspCosetHeight Γ C j q z)‖)
      ((E j (s.re : ℂ) (OrbitSurface.projection Γ z) -
        originalIncomingCuspWave Γ C j (s.re : ℂ) T (OrbitSurface.projection Γ z)).re) := by
  have hR : 1 < (s.re : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have h := Complex.hasSum_re (initial_remaining_cusp_series Γ C E hE j (s.re : ℂ) hR T z)
  have he : (fun q : CuspCosets Γ C j =>
      (initialRemainingCuspProfile (s.re : ℂ) T (cuspCosetHeight Γ C j q z)).re) =
      fun q => ‖initialRemainingCuspProfile s T (cuspCosetHeight Γ C j q z)‖ :=
    funext fun q => (initialRemainingCuspProfile_norm s T _ (UpperHalfPlane.im_pos _)).symm
  exact he ▸ h

end WP.V5.Stage1.EisensteinResidualClassical
