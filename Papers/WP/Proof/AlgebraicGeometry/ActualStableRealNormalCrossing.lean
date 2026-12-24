import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBoundaryMass

/-! Equations of two points of a normal ray identified by a deck matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar

open Complex

private theorem direction (s t : ℝ) :
    (fermiPoint t s : ℂ) =
      (Real.exp s : ℂ) * (1 + Real.exp (-t) * I) / (1 - Real.exp (-t) * I) := by
  have hn : (1 - (Real.exp (-t) : ℂ) * I) ≠ 0 := by
    intro h
    simpa [-Complex.ofReal_exp] using congrArg Complex.re h
  apply (eq_div_iff hn).mpr
  have h₁ : (fermiPoint t s).re = Real.exp s * Real.sinh t / Real.cosh t := rfl
  have h₂ : (fermiPoint t s).im = Real.exp s / Real.cosh t := rfl
  apply Complex.ext <;> simp [h₁, h₂, -Complex.ofReal_exp] <;> field_simp <;>
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg] <;> field_simp <;> ring

def bias (A : SL(2, ℝ)) (s : ℝ) := A 1 0 * Real.exp s + A 0 1 / Real.exp s
def spanRaw (A : SL(2, ℝ)) (s : ℝ) := A 1 0 * Real.exp s - A 0 1 / Real.exp s
def tau (A : SL(2, ℝ)) := A 0 0 + A 1 1
def spanDiag (A : SL(2, ℝ)) := A 0 0 - A 1 1

theorem crossing_iff (A : SL(2, ℝ)) (s t v : ℝ) :
    A • fermiPoint t s = fermiPoint v s ↔
      Real.exp (-v) * (tau A + bias A s) = Real.exp (-t) * (tau A - bias A s) ∧
      Real.exp (-v) * Real.exp (-t) * (spanRaw A s + spanDiag A) =
        spanRaw A s - spanDiag A := by
  have hd := UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) (fermiPoint t s)
  have hn (u : ℝ) : (1 - (Real.exp (-u) : ℂ) * I) ≠ 0 := by
    intro h
    simpa [-Complex.ofReal_exp] using congrArg Complex.re h
  change ((A 1 0 : ℂ) * ↑(fermiPoint t s) + (A 1 1 : ℂ)) ≠ 0 at hd
  have he (x : ℝ) : algebraMap ℝ ℝ x = x := rfl
  rw [← UpperHalfPlane.coe_inj, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [he]
  rw [div_eq_iff hd, direction, direction]
  have ht := hn t
  have hv := hn v
  rw [mul_comm ((Real.exp (-v) : ℂ))] at hv
  field_simp
  rw [Complex.ext_iff]
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, I_re, ofReal_re,
    one_im, I_im, ofReal_im]
  unfold tau bias spanRaw spanDiag
  field_simp
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith only [h, k]
  rintro ⟨h, k⟩
  constructor <;> linarith only [h, k]

end WP.Geometry.HyperbolicGaps.Normal
