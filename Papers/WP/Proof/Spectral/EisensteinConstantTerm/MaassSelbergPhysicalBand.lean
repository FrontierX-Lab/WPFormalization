import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialForceModel

/-! The smooth physical forcing difference and the subtracted band mass
combine to the exact sharp Maaß–Selberg boundary term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ComplexConjugate Interval

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The original smooth transition has the exact boundary correction
for two incoming/outgoing cusp wave combinations. -/
theorem maass_selberg_physical_band_boundary
    (s t a b c d : ℂ) {T : ℝ} (hT : 0<T) :
    let ξ (y : ℝ) := 1-Real.smoothTransition (y-T)
    let M := maassSelbergHeightWaves s a b
    let N := maassSelbergHeightWaves t c d
    let M₁ := maassSelbergHeightWavesDerivative s a b
    let N₁ := maassSelbergHeightWavesDerivative t c d
    let F (y : ℝ) := a*incomingCuspRadialDefect s T y+b*incomingCuspRadialDefect (1-s) T y
    let G (y : ℝ) := c*incomingCuspRadialDefect t T y+d*incomingCuspRadialDefect (1-t) T y
    (∫ y in T..T+1, (conj ((ξ y:ℂ)*N y)*F y-conj (G y)*((ξ y:ℂ)*M y))*((1/y^2:ℝ):ℂ))-
      (s*(1-s)-conj (t*(1-t)))*(∫ y in T..T+1,
        ((ξ y)^2*(1/y^2):ℝ) • (conj (N y)*M y)) =
      -(conj (N T)*M₁ T-conj (N₁ T)*M T) := by
  intro ξ M N M₁ N₁ F G
  let D := s*(1-s)-conj (t*(1-t))
  let χ (y : ℝ) := Real.smoothTransition (y-T)
  let ξ₁ (y : ℝ) := -deriv χ y
  let W (y : ℝ) := conj (N y)*M₁ y-conj (N₁ y)*M y
  let A (y : ℝ) := ((ξ y)^2*(1/y^2):ℝ) • (conj (N y)*M y)
  let B (y : ℝ) := (↑(2*ξ y*ξ₁ y):ℂ)*W y
  let W₁ (y : ℝ) := (conj (t*(1-t))-s*(1-s))*conj (N y)*M y*((1/y^2:ℝ):ℂ)
  have hI : uIcc T (T+1)⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
    exact fun _ hy => hT.trans_le hy.1
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hξ (y : ℝ) : HasDerivAt ξ (ξ₁ y) y :=
    ((hSmooth.differentiable (by simp) y).hasDerivAt).const_sub 1
  have hM (y : ℝ) (hy : y∈Ioi (0:ℝ)) := maass_selberg_height_waves_derivative s a b hy
  have hN (y : ℝ) (hy : y∈Ioi (0:ℝ)) := maass_selberg_height_waves_derivative t c d hy
  have hMC : ContinuousOn M (Ioi (0:ℝ)) := fun y hy => (hM y hy).1.continuousAt.continuousWithinAt
  have hNC : ContinuousOn N (Ioi (0:ℝ)) := fun y hy => (hN y hy).1.continuousAt.continuousWithinAt
  have hM₁C : ContinuousOn M₁ (Ioi (0:ℝ)) := fun y hy => (hM y hy).2.continuousAt.continuousWithinAt
  have hN₁C : ContinuousOn N₁ (Ioi (0:ℝ)) := fun y hy => (hN y hy).2.continuousAt.continuousWithinAt
  have hWC : ContinuousOn W (Ioi (0:ℝ)) :=
    ((Complex.continuous_conj.comp_continuousOn hNC).mul hM₁C).sub
      ((Complex.continuous_conj.comp_continuousOn hN₁C).mul hMC)
  have hξC : Continuous ξ := continuous_const.sub hSmooth.continuous
  have hξ₁C : Continuous ξ₁ := (hSmooth.continuous_deriv (by simp)).neg
  have hDen : ContinuousOn (fun y : ℝ => 1/y^2) (Ioi (0:ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn (fun y hy => pow_ne_zero _ hy.ne')
  have hAC : ContinuousOn A (Ioi (0:ℝ)) :=
    (((hξC.pow 2).continuousOn).mul hDen).smul ((Complex.continuous_conj.comp_continuousOn hNC).mul hMC)
  have hBC : ContinuousOn B (Ioi (0:ℝ)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_const.mul hξC).mul hξ₁C).continuousOn).mul hWC
  have hAI := (hAC.mono hI).intervalIntegrable (μ:=volume)
  have hBI := (hBC.mono hI).intervalIntegrable (μ:=volume)
  have hRow (y : ℝ) (hy : y∈uIcc T (T+1)) :
      B y-D*A y=(↑(2*ξ y*ξ₁ y):ℂ)*W y+(ξ y:ℂ)^2*W₁ y := by
    dsimp only [A,B,W₁,D]
    rw [Complex.real_smul]
    push_cast
    ring
  have hIntegrable : IntervalIntegrable (fun y =>
      (↑(2*ξ y*ξ₁ y):ℂ)*W y+(ξ y:ℂ)^2*W₁ y) volume T (T+1) :=
    (hBI.sub (hAI.const_mul D)).congr (fun y hy => hRow y (uIoc_subset_uIcc hy))
  have hT0 : ξ T=1 := by simp [ξ,Real.smoothTransition.zero_of_nonpos]
  have hT1 : ξ (T+1)=0 := by
    change 1-Real.smoothTransition (T+1-T)=0
    rw [add_sub_cancel_left,Real.smoothTransition.one_of_one_le le_rfl,sub_self]
  have hW := maass_selberg_cutoff_wronskian_boundary T (T+1) ξ ξ₁ W W₁
    (fun y _ => hξ y) (fun y hy => maass_selberg_wronskian_height_derivative s t a b c d (hI hy))
    hIntegrable hT0 hT1
  change (∫ y in T..T+1, _)-D*(∫ y in T..T+1,A y)=-W T
  rw [show (∫ y in T..T+1, _)=(∫ y in T..T+1,B y) from
    intervalIntegral.integral_congr (fun y hy => maass_selberg_radial_force_difference s t a b c d T (hI hy)),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub hBI (hAI.const_mul D)]
  exact (intervalIntegral.integral_congr hRow).trans hW

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
