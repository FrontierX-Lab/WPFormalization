import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-! The fixed two-dimensional Fourier smoothing used on compact local
charts is a genuine Hilbert–Schmidt factor. -/

noncomputable section
set_option autoImplicit false

open Filter InnerProductSpace MeasureTheory UnitAddTorus
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def reciprocalQuadratic (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2)⁻¹

private theorem reciprocalQuadratic_summable : Summable reciprocalQuadratic := by
  have h := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by norm_num)
  apply h.of_norm_bounded_eventually
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn0 : n ≠ 0 := by simpa using hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hPos : 0 < (n : ℝ) ^ 2 := by positivity
  rw [reciprocalQuadratic,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [one_div]
  exact inv_anti₀ hPos (le_add_of_nonneg_left zero_le_one)

private def planeFourierWeight (n : Fin 2 → ℤ) : ℂ :=
  ((1 + (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)⁻¹ : ℝ)

private theorem planeFourierWeight_norm_le_one (n : Fin 2 → ℤ) : ‖planeFourierWeight n‖ ≤ 1 := by
  unfold planeFourierWeight
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply inv_le_one_of_one_le₀
  nlinarith only [sq_nonneg (n 0 : ℝ),sq_nonneg (n 1 : ℝ)]

-- Reindex the two Fourier frequencies as a product of integer families.
private theorem planeFourierWeight_square_summable :
    Summable (fun n => ‖planeFourierWeight n‖ ^ 2) := by
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff]
  let g (p : ℤ × ℤ) := reciprocalQuadratic p.1 * reciprocalQuadratic p.2
  have hg (n : ℤ) : 0 ≤ reciprocalQuadratic n := by unfold reciprocalQuadratic; positivity
  have hMajor : Summable g := reciprocalQuadratic_summable.mul_of_nonneg
    reciprocalQuadratic_summable hg hg
  apply hMajor.of_nonneg_of_le (fun p => sq_nonneg _)
  intro p
  let a := (p.1 : ℝ) ^ 2
  let b := (p.2 : ℝ) ^ 2
  change ‖(((1 + a + b)⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ((1 + a + b)⁻¹) ^ 2 ≤ (1 + a)⁻¹ * (1 + b)⁻¹
  rw [inv_pow,← mul_inv]
  apply inv_anti₀ (by positivity)
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  nlinarith only [sq_nonneg a,sq_nonneg b,mul_nonneg ha hb,ha,hb]

private def diagonalValue {I : Type*} (w : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (f : lp (fun _ : I => ℂ) 2) : lp (fun _ : I => ℂ) 2 :=
  ⟨fun i => w i * f i,(lp.memℓp f).mono' (fun i => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i))⟩

private def diagonal {I : Type*} (w : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := diagonalValue w hw
      map_add' := fun f g => by ext i; exact mul_add (w i) (f i) (g i)
      map_smul' := fun c f => by
        ext i
        change w i * (c * f i) = c * (w i * f i)
        ring } 1 (fun f => by
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖w i * f i‖ ≤ ‖f i‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw i))

private abbrev TorusL2 := Lp ℂ 2 (Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

/-- Invert the positive quadratic Fourier weight on the fixed two-torus. -/
def compactChartFourierSmoothing : TorusL2 →L[ℂ] TorusL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal planeFourierWeight planeFourierWeight_norm_le_one).comp
      (mFourierBasis (d := Fin 2)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem compactChartFourierSmoothing_repr (v : TorusL2) (i : Fin 2 → ℤ) :
    (mFourierBasis (d := Fin 2)).repr (compactChartFourierSmoothing v) i =
      planeFourierWeight i * (mFourierBasis (d := Fin 2)).repr v i := by
  let b := mFourierBasis (d := Fin 2)
  change b.repr (b.repr.symm
    (diagonal planeFourierWeight planeFourierWeight_norm_le_one (b.repr v))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem compactChartFourierSmoothing_on_basis (i : Fin 2 → ℤ) :
    compactChartFourierSmoothing (mFourierBasis i) = planeFourierWeight i • mFourierBasis i := by
  classical
  let b := mFourierBasis (d := Fin 2)
  apply b.repr.injective
  change b.repr (b.repr.symm
    (diagonal planeFourierWeight planeFourierWeight_norm_le_one (b.repr (b i)))) =
    b.repr (planeFourierWeight i • b i)
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul,b.repr_self]
  ext j
  change planeFourierWeight j * lp.single (E := fun _ : Fin 2 → ℤ => ℂ) 2 i 1 j =
    planeFourierWeight i * lp.single (E := fun _ : Fin 2 → ℤ => ℂ) 2 i 1 j
  by_cases h : j = i
  · subst j
    rfl
  · simp [lp.single_apply,h,Ne.symm h]

/-- The fixed inverse Fourier weight is self-adjoint on the measured
chart, so the local elliptic factor may also be read through the adjoint. -/
theorem compactChartFourierSmoothing_adjoint :
    compactChartFourierSmoothing.adjoint = compactChartFourierSmoothing := by
  let b := mFourierBasis (d := Fin 2)
  apply ContinuousLinearMap.ext
  intro v
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right,
    compactChartFourierSmoothing_on_basis,inner_smul_left,← b.repr_apply_apply,
    compactChartFourierSmoothing_repr]
  simp only [planeFourierWeight,Complex.conj_ofReal,b]

/-- The actual chart operator satisfies the summability hypothesis of the
localized Hilbert–Schmidt trace passage. -/
theorem compactChartFourierSmoothing_isHilbertSchmidt :
    Summable (fun i : Fin 2 → ℤ => ‖compactChartFourierSmoothing (mFourierBasis i)‖ ^ 2) := by
  simp_rw [compactChartFourierSmoothing_on_basis,norm_smul,
    (mFourierBasis (d := Fin 2)).orthonormal.norm_eq_one,mul_one]
  exact planeFourierWeight_square_summable

/-- An actual compact localization factored through the fixed chart
inverse quadratic weight has a common summable diagonal majorant. The
middle phase may live in a different Hilbert space at each waist. -/
theorem compactChartFourierSmoothing_uniform_majorant {P : Type*} {H : P → Type*}
    [∀ p, NormedAddCommGroup (H p)] [∀ p, NormedSpace ℂ (H p)]
    (T : ∀ p, TorusL2 →L[ℂ] H p) (M : ℝ) (hT : ∀ p, ‖T p‖ ≤ M) :
    ∃ b : (Fin 2 → ℤ) → ℝ, Summable b ∧ ∀ i p,
      ‖T p (compactChartFourierSmoothing (mFourierBasis i))‖ ^ 2 ≤ b i := by
  refine ⟨fun i => M ^ 2 * ‖compactChartFourierSmoothing (mFourierBasis i)‖ ^ 2,
    compactChartFourierSmoothing_isHilbertSchmidt.mul_left _,?_⟩
  intro i p
  change ‖T p (compactChartFourierSmoothing (mFourierBasis i))‖ ^ 2 ≤
    M ^ 2 * ‖compactChartFourierSmoothing (mFourierBasis i)‖ ^ 2
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact ((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT p) (norm_nonneg _))

end WP.V5.Spectral.SchulzeExact
