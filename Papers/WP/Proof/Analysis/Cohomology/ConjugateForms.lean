import Papers.WP.Proof.Analysis.Cohomology.CoefficientMaps

/-! Actual conjugation of form values. Its fixed forms are exactly real-valued
alternating tensors, in every degree and every original chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open ProjectiveDeRham ProjectiveWedge ExteriorCoefficients

 def conjugateForm (n : ℕ) : atlasForms n →ₗ[ℝ] atlasForms n :=
  coefficientMap (Complex.conjCLE : ℂ →L[ℝ] ℂ) n

@[simp] theorem conjugateForm_apply (n : ℕ) (w : atlasForms n)
    (i : Bool) (z : ℂ) (v : Fin n → ℂ) :
    ((conjugateForm n w).val i).val z v = starRingEnd ℂ ((w.val i).val z v) := rfl

theorem conjugateForm_involutive (n : ℕ) : Function.Involutive (conjugateForm n) := by
  intro w
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [conjugateForm_apply, starRingEnd_self_apply]

/-- No coefficient-model condition: all actual tensor values are real. -/
theorem conjugateForm_fixed_iff (n : ℕ) (w : atlasForms n) :
    conjugateForm n w = w ↔ ∀ (i : Bool) (z : ℂ) (v : Fin n → ℂ), ((w.val i).val z v).im = 0 := by
  constructor
  · intro h i z v
    apply Complex.conj_eq_iff_im.mp
    exact congrArg (fun a : atlasForms n => (a.val i).val z v) h
  · intro h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    exact Complex.conj_eq_iff_im.mpr (h i z v)

 theorem conjugateForm_differential (n : ℕ) (w : atlasForms n) :
    conjugateForm (n + 1) (atlasDifferential n w) = atlasDifferential n (conjugateForm n w) :=
  (differential_coefficientMap _ n w).symm

 def totalConjugation : TotalForm →ₗ[ℝ] TotalForm where
  toFun a := (conjugateForm 0 a.1, conjugateForm 1 a.2.1, conjugateForm 2 a.2.2)
  map_add' a b := by
    change (conjugateForm 0 (a.1 + b.1), conjugateForm 1 (a.2.1 + b.2.1),
      conjugateForm 2 (a.2.2 + b.2.2)) = _
    simp only [map_add]
    rfl
  map_smul' r a := by
    change (conjugateForm 0 (r • a.1), conjugateForm 1 (r • a.2.1),
      conjugateForm 2 (r • a.2.2)) = _
    simp only [map_smul]
    rfl

 theorem totalConjugation_involutive : Function.Involutive totalConjugation := by
  intro a
  change (conjugateForm 0 (conjugateForm 0 a.1), conjugateForm 1 (conjugateForm 1 a.2.1),
    conjugateForm 2 (conjugateForm 2 a.2.2)) = a
  rw [conjugateForm_involutive, conjugateForm_involutive, conjugateForm_involutive]
  rfl

@[simp] theorem evaluate_conjugation_scalar (a : TotalForm) (i : Bool) (z : ℂ) :
    (evaluate (totalConjugation a) i z).scalar = starRingEnd ℂ (evaluate a i z).scalar := rfl
@[simp] theorem evaluate_conjugation_x (a : TotalForm) (i : Bool) (z : ℂ) :
    (evaluate (totalConjugation a) i z).x = starRingEnd ℂ (evaluate a i z).x := rfl
@[simp] theorem evaluate_conjugation_y (a : TotalForm) (i : Bool) (z : ℂ) :
    (evaluate (totalConjugation a) i z).y = starRingEnd ℂ (evaluate a i z).y := rfl
@[simp] theorem evaluate_conjugation_xy (a : TotalForm) (i : Bool) (z : ℂ) :
    (evaluate (totalConjugation a) i z).xy = starRingEnd ℂ (evaluate a i z).xy := rfl

 theorem totalConjugation_mul (a b : TotalForm) : totalConjugation (a * b) = totalConjugation a * totalConjugation b := by
  apply evaluate_injective
  rw [evaluate_mul]
  funext i z
  apply Coeff2.ext <;> simp [evaluate_mul]

 theorem totalConjugation_one : totalConjugation 1 = 1 := by
  apply evaluate_injective
  funext i z
  apply Coeff2.ext <;> simp

/-- Complex conjugation acts on the actual total exterior algebra over the reals. -/
 def conjugationEquiv : TotalForm ≃ₐ[ℝ] TotalForm where
  toFun := totalConjugation
  invFun := totalConjugation
  left_inv := totalConjugation_involutive
  right_inv := totalConjugation_involutive
  map_add' := map_add totalConjugation
  map_mul' := totalConjugation_mul
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, totalConjugation_one]

 theorem totalConjugation_parity (a : TotalForm) :
    totalConjugation (parityEquiv a) = parityEquiv (totalConjugation a) := by
  change (conjugateForm 0 a.1, conjugateForm 1 (-a.2.1), conjugateForm 2 a.2.2) =
    (conjugateForm 0 a.1, -conjugateForm 1 a.2.1, conjugateForm 2 a.2.2)
  rw [map_neg]

 theorem totalConjugation_differential (a : TotalForm) :
    totalConjugation (totalDifferential a) = totalDifferential (totalConjugation a) := by
  change (conjugateForm 0 0, conjugateForm 1 (atlasDifferential 0 a.1),
    conjugateForm 2 (atlasDifferential 1 a.2.1)) =
    (0, atlasDifferential 0 (conjugateForm 0 a.1), atlasDifferential 1 (conjugateForm 1 a.2.1))
  rw [map_zero, conjugateForm_differential, conjugateForm_differential]

end WP.Geometry.ProjectiveRealCohomology
