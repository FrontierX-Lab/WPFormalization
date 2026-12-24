import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transform the actual radial Fermi differential expression into the
fixed Lebesgue area coordinate used across the pinching family. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The exact Fermi radial expression in the area coordinate
a = ell sinh(r). Its first-order term is the derivative of ell²+a². -/
theorem pinching_radial_expression (ell r : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    let a (x : ℝ) := ell * Real.sinh x
    let g := f ∘ a
    deriv (deriv g) r + (Real.sinh r / Real.cosh r) • deriv g r =
      (ell ^ 2 + a r ^ 2) • deriv (deriv f) (a r) + (2 * a r) • deriv f (a r) := by
  let a (x : ℝ) := ell * Real.sinh x
  let b (x : ℝ) := ell * Real.cosh x
  have ha (x : ℝ) : HasDerivAt a (b x) x := (Real.hasDerivAt_sinh x).const_mul ell
  have hb (x : ℝ) : HasDerivAt b (a x) x := (Real.hasDerivAt_cosh x).const_mul ell
  have hF := hf.differentiable (by norm_num)
  have hSecond : Differentiable ℝ (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,contDiff_succ_iff_deriv] at hf
    exact hf.2.2.differentiable (by norm_num)
  have hFirst : deriv (f ∘ a) = fun x => b x • deriv f (a x) := by
    funext x
    exact ((hF (a x)).hasDerivAt.scomp x (ha x)).deriv
  have hProduct := ((hb r).smul ((hSecond (a r)).hasDerivAt.scomp r (ha r))).deriv
  change deriv (fun x => b x • deriv f (a x)) r =
    b r • (b r • deriv (deriv f) (a r)) + a r • deriv f (a r) at hProduct
  have hDrift : Real.sinh r / Real.cosh r * b r = a r := by
    unfold a b
    field_simp [(Real.cosh_pos r).ne']
    <;> ring
  have hSquare : b r * b r = ell ^ 2 + a r ^ 2 := by
    have hC : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 :=
      by linarith only [Real.cosh_sq_sub_sinh_sq r]
    calc
      _ = ell ^ 2 * Real.cosh r ^ 2 := by unfold b; ring
      _ = _ := by rw [hC]; unfold a; ring
  change deriv (deriv (f ∘ a)) r + _ = _
  rw [hFirst]
  change deriv (fun x => b x • deriv f (a x)) r +
    (Real.sinh r / Real.cosh r) • (b r • deriv f (a r)) =
      (ell ^ 2 + a r ^ 2) • deriv (deriv f) (a r) + (2 * a r) • deriv f (a r)
  rw [hProduct]
  simp only [smul_smul,hSquare,hDrift]
  rw [add_assoc, ← add_smul, two_mul]

/-- The original cusp radial expression y² d²/dy² in the positive area
coordinate a=y⁻¹ agrees with the zero-waist cylinder coefficients. -/
theorem pinching_cusp_radial_expression (y : ℝ) (hy : y ≠ 0)
    (f : ℝ → ℂ) (hf : ContDiffAt ℝ 2 f y⁻¹) :
    y ^ 2 • deriv (deriv (fun t : ℝ => f t⁻¹)) y =
      (y⁻¹) ^ 2 • deriv (deriv f) y⁻¹ + (2 * y⁻¹) • deriv f y⁻¹ := by
  let a (t : ℝ) := t⁻¹
  let b (t : ℝ) := -(t ^ 2)⁻¹
  let c (t : ℝ) := 2 * (t ^ 3)⁻¹
  have hA (t : ℝ) (ht : t ≠ 0) : HasDerivAt a (b t) t := hasDerivAt_inv ht
  have hB : HasDerivAt b (c y) y := by
    have hPow := (hasDerivAt_id y).pow 2
    change HasDerivAt (fun t : ℝ => t ^ 2) (((2 : ℕ) : ℝ) * y ^ (2 - 1) * 1) y at hPow
    norm_num at hPow
    have hInv := (hPow.inv (pow_ne_zero 2 hy)).neg
    change HasDerivAt b (-(-(2 * y) / (y ^ 2) ^ 2)) y at hInv
    have he : -(-(2 * y) / (y ^ 2) ^ 2) = c y := by
      unfold c
      field_simp [hy]
    exact he ▸ hInv
  have hSecond : ContDiffAt ℝ 1 (deriv f) (a y) := hf.derivWithin (by norm_num)
  have hEq : deriv (f ∘ a) =ᶠ[𝓝 y] fun t => b t • deriv f (a t) := by
    have hN : {t : ℝ | t ≠ 0} ∈ 𝓝 y :=
      (isClosed_eq continuous_id continuous_const).isOpen_compl.mem_nhds hy
    have hF := (hA y hy).continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [hN,hF] with t ht htF
    exact ((htF.differentiableAt (by norm_num)).hasDerivAt.scomp t (hA t ht)).deriv
  have hSecond' := (hSecond.differentiableAt (by norm_num)).hasDerivAt.scomp y (hA y hy)
  have hProduct := (hB.smul hSecond').deriv
  change deriv (fun t => b t • deriv f (a t)) y =
    b y • (b y • deriv (deriv f) (a y)) + c y • deriv f (a y) at hProduct
  change y ^ 2 • deriv (deriv (f ∘ a)) y =
    (a y) ^ 2 • deriv (deriv f) (a y) + (2 * a y) • deriv f (a y)
  rw [hEq.deriv_eq,hProduct]
  have h₁ : y ^ 2 * c y = 2 * a y := by unfold c a; field_simp [hy]
  have h₂ : y ^ 2 * (b y * b y) = (a y) ^ 2 := by unfold b a; field_simp [hy]
  simp only [smul_add,smul_smul,h₁,h₂]

end WP.V5.Spectral.SchulzeExact
