import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalRadialCutoffAdjoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Exact cutoff product for the divergence form in physical area coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.SchulzeExact

private theorem deriv_ofReal_profile (f : ℝ → ℝ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    deriv (fun y => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).deriv

/-- The radial cylinder expression is a divergence for the physical
area measure, with coefficient `ℓ²+a²` even at zero. -/
theorem pinching_radial_divergence_form (ℓ a : ℝ) (u : ℝ → ℂ) (hu : ContDiffAt ℝ 2 u a) :
    deriv (fun x => ((ℓ ^ 2 + x ^ 2 : ℝ) : ℂ) * deriv u x) a =
      (ℓ ^ 2 + a ^ 2) • deriv (deriv u) a + (2 * a) • deriv u a := by
  let m (x : ℝ) : ℝ := ℓ ^ 2 + x ^ 2
  let M (x : ℝ) : ℂ := m x
  have hM : HasDerivAt M ((2 * a : ℝ) : ℂ) a := by
    have h : HasDerivAt m (2 * a) a := by
      have h' := ((hasDerivAt_id' a).pow 2).const_add (ℓ ^ 2)
      change HasDerivAt m (((2 : ℕ) : ℝ) * a ^ (2 - 1) * 1) a at h'
      norm_num at h'
      exact h'
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a h
  have hUD := (hu.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have h : deriv (M * deriv u) a =
      (2 * a) • deriv u a + (ℓ ^ 2 + a ^ 2) • deriv (deriv u) a :=
    (hM.mul hUD.hasDerivAt).deriv
  exact h.trans (add_comm _ _)

/-- Radial divergence receives the physical commutator with coefficient
`m * deriv κ`. For the cylinder `m a = ℓ²+a²`, including zero waist. -/
theorem physical_radial_divergence_cutoff_product
    (m κ : ℝ → ℝ) (hm : ContDiff ℝ 1 m) (hκ : ContDiff ℝ 2 κ)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) (a : ℝ) :
    deriv (fun x => (m x : ℂ) * deriv (fun y => (κ y : ℂ) * u y) x) a -
      (κ a : ℂ) * deriv (fun x => (m x : ℂ) * deriv u x) a =
    physicalRadialCutoffDifferential (fun x => m x * deriv κ x) u a := by
  let B (x : ℝ) := m x * deriv κ x
  let W (x : ℝ) : ℂ := B x
  let C (x : ℝ) : ℂ := κ x
  let M (x : ℝ) : ℂ := m x
  let J (x : ℝ) := M x * deriv u x
  have hκ' : ContDiff ℝ 1 (deriv κ) := by
    have h := hκ
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
    exact h.2.2
  have hu' : ContDiff ℝ 1 (deriv u) := by
    have h := hu
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
    exact h.2.2
  have hκd : Differentiable ℝ κ := hκ.differentiable (by norm_num)
  have hCd : Differentiable ℝ C := Complex.ofRealCLM.differentiable.comp hκd
  have hMd : Differentiable ℝ M := Complex.ofRealCLM.differentiable.comp
    (hm.differentiable (by norm_num))
  have hBd : Differentiable ℝ B := (hm.differentiable (by norm_num)).mul
    (hκ'.differentiable (by norm_num))
  have hWd : Differentiable ℝ W := Complex.ofRealCLM.differentiable.comp hBd
  have hJd : Differentiable ℝ J := hMd.mul (hu'.differentiable (by norm_num))
  have hUd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hC (x : ℝ) : deriv C x = ((deriv κ x : ℝ) : ℂ) := deriv_ofReal_profile κ x (hκd x)
  have hW (x : ℝ) : deriv W x = ((deriv B x : ℝ) : ℂ) := deriv_ofReal_profile B x (hBd x)
  have hFirst : (fun x => M x * deriv (fun y => C y * u y) x) =
      W * u + C * J := by
    funext x
    rw [deriv_fun_mul (hCd x) (hUd x), hC x]
    simp only [Pi.add_apply, Pi.mul_apply, J, W, B, Complex.ofReal_mul]
    ring
  change deriv (fun x => M x * deriv (fun y => C y * u y) x) a - C a * deriv J a =
    physicalRadialCutoffDifferential B u a
  rw [hFirst, deriv_add ((hWd.mul hUd) a) ((hCd.mul hJd) a),
    deriv_mul (hWd a) (hUd a), deriv_mul (hCd a) (hJd a), hC a, hW a]
  simp only [physicalRadialCutoffDifferential, J, W, B, Complex.ofReal_mul]
  ring

end WP.V5.Spectral.SchulzeExact
