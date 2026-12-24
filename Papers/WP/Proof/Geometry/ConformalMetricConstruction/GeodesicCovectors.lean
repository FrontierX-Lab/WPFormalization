import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Complex expressions for the original conformal acceleration and logarithmic derivative. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function InnerProductSpace Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- The complex coefficient whose real pairing with a velocity is the
original real covector evaluated on that velocity. -/
def complexCoefficient (L : ℂ →L[ℝ] ℝ) : ℂ := (L 1 : ℂ) - (L I : ℂ) * I

theorem complexCoefficient_real_pair (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ((complexCoefficient L) * v).re = L v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have hL : L v = v.re * L 1 + v.im * L I := by
    nth_rw 1 [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hL, complexCoefficient]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem complexCoefficient_add (L K : ℂ →L[ℝ] ℝ) :
    complexCoefficient (L + K) = complexCoefficient L + complexCoefficient K := by
  simp [complexCoefficient]
  ring

theorem complexCoefficient_comp_mul (L : ℂ →L[ℝ] ℝ) (d : ℂ) :
    complexCoefficient (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)) =
      d * complexCoefficient L := by
  let A := complexCoefficient L
  have h₁ := (complexCoefficient_real_pair L (1 * d)).symm
  have hI := (complexCoefficient_real_pair L (I * d)).symm
  change (L (1 * d) : ℂ) - (L (I * d) : ℂ) * I = d * A
  rw [h₁, hI, one_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, A] <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- An algebraic expression for the two terms of the exact original real
geodesic acceleration. It uses the same half-logarithmic weight. -/
theorem geodesicAcceleration_eq_complexCoefficient (i : ℕ) (z v : ℂ) :
    geodesicAcceleration w i z v =
      -(v ^ 2) * complexCoefficient (fderiv ℝ (halfLogWeight w i) z) := by
  let L := fderiv ℝ (halfLogWeight w i) z
  have hL := (complexCoefficient_real_pair L v).symm
  change ‖v‖ ^ 2 • ((L 1 : ℂ) + (L I : ℂ) * I) - (2 * L v) • v =
    -(v ^ 2) * complexCoefficient L
  rw [← Complex.normSq_eq_norm_sq, hL]
  apply Complex.ext <;>
    simp [complexCoefficient, Complex.real_smul, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, pow_two] <;> ring

/-- A holomorphic derivative acts on real tangent vectors by complex multiplication. -/
theorem real_fderiv_holomorphic_mul {Q : ℂ → ℂ} {z : ℂ}
    (hQ : DifferentiableAt ℂ Q z) : fderiv ℝ Q z =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv Q z)).restrictScalars ℝ :=
  ((hQ.hasDerivAt.hasFDerivAt).restrictScalars ℝ).fderiv

/-- The coefficient of the derivative of `log ‖Q‖² / 2` is the actual
holomorphic logarithmic derivative, on the nonzero locus of Q. -/
theorem complexCoefficient_halfLog_norm_sq {Q : ℂ → ℂ} {z : ℂ}
    (hQ : DifferentiableAt ℂ Q z) (hz : Q z ≠ 0) :
    complexCoefficient (fderiv ℝ (fun q ↦ Real.log (‖Q q‖ ^ 2) / 2) z) = deriv Q z / Q z := by
  let L := fderiv ℝ Q z
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let F (q : ℂ) := Real.log (‖Q q‖ ^ 2) / 2
  have hN : ‖Q z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hDer := A.hasFDerivAt.comp z ((hQ.restrictScalars ℝ).hasFDerivAt.norm_sq.log hN)
  have hF (v : ℂ) : fderiv ℝ F z v = ((deriv Q z / Q z) * v).re := by
    have hFn : F = A ∘ (fun q ↦ Real.log (‖Q q‖ ^ 2)) := by
      funext q
      simp [F, A, div_eq_mul_inv, mul_comm]
    rw [hFn, hDer.fderiv]
    simp only [A, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, two_nsmul, add_apply, innerSL_apply_apply, ← two_mul]
    change (2 : ℝ)⁻¹ * ((‖Q z‖ ^ 2)⁻¹ * (2 * ⟪Q z, L v⟫_ℝ)) = _
    have hLv : L v = v * deriv Q z := by
      change fderiv ℝ Q z v = _
      rw [real_fderiv_holomorphic_mul hQ]
      rfl
    have hMul : L v * conj (Q z) = ((‖Q z‖ ^ 2 : ℝ) : ℂ) *
        ((deriv Q z / Q z) * v) := by
      rw [hLv, Complex.ofReal_pow, ← Complex.mul_conj']
      field_simp [hz]
    rw [Complex.inner, hMul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hN]
  change complexCoefficient (fderiv ℝ F z) = _
  unfold complexCoefficient
  rw [hF 1, hF I, mul_one]
  apply Complex.ext <;> simp [Complex.mul_re]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
