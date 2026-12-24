import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace WP.Analysis.PainleveMirror

abbrev MirrorState := ℂ × ℂ
abbrev MirrorInput := ℂ × (ℂ × (ℂ × MirrorState))

/-- The actual mirror vector field after `z=z₀+sZ`, `theta=sT`, `xi=s⁻²Q`. -/
def scaledField (s : ℝ) (z₀ : ℂ) (p : ℂ × MirrorState) : MirrorState :=
  let z := z₀ + (s : ℂ) * p.1
  let T := p.2.1
  let Q := p.2.2
  (1 - (3 / 2 : ℂ) * z * (s : ℂ) ^ 4 * T ^ 4 -
      (3 / 2 : ℂ) * (s : ℂ) ^ 5 * T ^ 5 - (1 / 2 : ℂ) * (s : ℂ) ^ 4 * Q * T ^ 6,
    (9 / 2 : ℂ) * z ^ 2 * (s : ℂ) ^ 4 * T +
      (27 / 2 : ℂ) * z * (s : ℂ) ^ 5 * T ^ 2 + 9 * (s : ℂ) ^ 6 * T ^ 3 +
      6 * z * (s : ℂ) ^ 4 * Q * T ^ 3 +
      (15 / 2 : ℂ) * (s : ℂ) ^ 5 * Q * T ^ 4 + (3 / 2 : ℂ) * (s : ℂ) ^ 4 * Q ^ 2 * T ^ 5)

/-- Polynomial residual after extracting the uniform small factor `s⁴`. All variables here
are complex; in particular the derivative used below is the complex Fréchet derivative. -/
def scaledResidual (p : MirrorInput) : MirrorState :=
  let s := p.1
  let z := p.2.1 + s * p.2.2.1
  let T := p.2.2.2.1
  let Q := p.2.2.2.2
  (-(3 / 2 : ℂ) * z * T ^ 4 - (3 / 2 : ℂ) * s * T ^ 5 - (1 / 2 : ℂ) * Q * T ^ 6,
    (9 / 2 : ℂ) * z ^ 2 * T + (27 / 2 : ℂ) * z * s * T ^ 2 +
      9 * s ^ 2 * T ^ 3 + 6 * z * Q * T ^ 3 +
      (15 / 2 : ℂ) * s * Q * T ^ 4 + (3 / 2 : ℂ) * Q ^ 2 * T ^ 5)

theorem scaledField_eq_original (s : ℝ) (hs : s ≠ 0) (z₀ Z : ℂ) (w : MirrorState) :
    scaledField s z₀ (Z,w) =
      (thetaField (z₀ + (s : ℂ) * Z) ((s : ℂ) * w.1) ((s : ℂ) ^ (-2 : ℤ) * w.2),
       (s : ℂ) ^ 3 * xiField (z₀ + (s : ℂ) * Z) ((s : ℂ) * w.1)
         ((s : ℂ) ^ (-2 : ℤ) * w.2)) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  apply Prod.ext
  all_goals simp only [scaledField, thetaField, xiField, zpow_neg, zpow_ofNat]
  all_goals field_simp
  all_goals ring

theorem scaledField_eq_residual (s : ℝ) (z₀ Z : ℂ) (w : MirrorState) :
    scaledField s z₀ (Z,w) = (1,0) + (s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w) := by
  ext <;> simp [scaledField, scaledResidual, smul_eq_mul] <;> ring

theorem scaledResidual_contDiff : ContDiff ℂ ⊤ scaledResidual := by
  unfold scaledResidual
  fun_prop

theorem scaledField_differentiable (s : ℝ) (z₀ : ℂ) : Differentiable ℂ (scaledField s z₀) := by
  unfold scaledField
  fun_prop

/-- In the energy-scale notation `s=A⁻¹/²`, the second physical coordinate is exactly `A Q`. -/
theorem inverse_sqrt_scale (A : ℝ) (hA : 0 < A) :
    0 < (Real.sqrt A)⁻¹ ∧ (((Real.sqrt A)⁻¹ : ℝ) : ℂ) ^ (-2 : ℤ) = (A : ℂ) := by
  constructor
  · exact inv_pos.mpr (Real.sqrt_pos.mpr hA)
  · simp only [zpow_neg, zpow_ofNat, Complex.ofReal_inv, inv_pow, inv_inv]
    norm_cast
    exact Real.sq_sqrt hA.le

end WP.Analysis.PainleveMirror
