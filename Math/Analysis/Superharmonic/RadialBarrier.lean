module

public import Math.Analysis.Superharmonic.LocalMinimum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic

/-! A strictly subharmonic reciprocal radial barrier on an ordinary
Euclidean annulus. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Metric InnerProductSpace
open scoped Topology Laplacian

namespace WP.Analysis

private def squaredRadial (a b : ℝ) (t : ℝ) : ℝ := (a + t) ^ 2 + b ^ 2

private theorem hasDerivAt_squaredRadial (a b t : ℝ) :
    HasDerivAt (squaredRadial a b) (2 * (a + t)) t := by
  have hLine : HasDerivAt (fun x : ℝ => a + x) 1 t := by
    simpa only [id_eq] using! (hasDerivAt_id t).const_add a
  simpa only [squaredRadial, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_one] using!
    (hLine.fun_pow 2).add_const (b ^ 2)

private theorem deriv_radial_reciprocal (a b : ℝ) {t : ℝ} (hn : squaredRadial a b t ≠ 0) :
    deriv (fun r => (squaredRadial a b r)⁻¹) t =
      (-(2 * (a + t))) / squaredRadial a b t ^ 2 :=
  ((hasDerivAt_squaredRadial a b t).inv hn).deriv

private theorem second_deriv_radial_reciprocal (a b : ℝ) (hn : a ^ 2 + b ^ 2 ≠ 0) :
    deriv (deriv (fun r => (squaredRadial a b r)⁻¹)) 0 =
      (8 * a ^ 2 - 2 * (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2) ^ 3 := by
  have hCont : Continuous (squaredRadial a b) := by unfold squaredRadial; fun_prop
  have h₀ : squaredRadial a b 0 ≠ 0 := by simpa [squaredRadial] using hn
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), squaredRadial a b t ≠ 0 :=
    hCont.continuousAt.eventually_ne h₀
  have hSeq : deriv (fun r => (squaredRadial a b r)⁻¹) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (-(2 * (a + t))) / squaredRadial a b t ^ 2 :=
    hNear.mono (fun _ ht => deriv_radial_reciprocal a b ht)
  rw [hSeq.deriv_eq]
  have hNum : HasDerivAt (fun t => -(2 * (a + t))) (-2) 0 := by
    simpa only [Pi.neg_apply, id_eq, mul_one] using!
      (((hasDerivAt_id (0 : ℝ)).const_add a).const_mul 2).neg
  have hDy := (hasDerivAt_squaredRadial a b 0).pow 2
  have hQuot := (hNum.div hDy (pow_ne_zero _ h₀)).deriv
  change deriv (fun t => -(2 * (a + t)) / squaredRadial a b t ^ 2) 0 = _ at hQuot
  rw [hQuot]
  simp only [Pi.pow_apply, squaredRadial, add_zero]
  field_simp
  ring

def reciprocalRadial (c z : ℂ) : ℝ := (Complex.normSq (z - c))⁻¹

private theorem contDiff_normSq' (n : ℕ∞) : ContDiff ℝ n Complex.normSq := by
  have hr : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  convert (hr.mul hr).add (hi.mul hi) using 1
  funext z
  simp [Complex.normSq_apply]

theorem reciprocalRadial_smooth (c : ℂ) : ContDiffOn ℝ 2 (reciprocalRadial c) {c}ᶜ := by
  have h : ContDiff ℝ 2 (fun z : ℂ => Complex.normSq (z - c)) :=
    (contDiff_normSq' 2).comp (contDiff_id.sub contDiff_const)
  apply h.contDiffOn.inv
  intro z hz
  exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)).ne'

theorem laplacian_reciprocalRadial_pos (c z : ℂ) (hz : z ≠ c) :
    0 < Δ (reciprocalRadial c) z := by
  let a := (z - c).re
  let b := (z - c).im
  have hNorm : a ^ 2 + b ^ 2 = Complex.normSq (z - c) := by
    simp [a,b,Complex.normSq_apply,pow_two]
  have hq : 0 < a ^ 2 + b ^ 2 := hNorm.symm ▸
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
  have hH : (fun t : ℝ => reciprocalRadial c (z + t • (1 : ℂ))) =
      (fun t => (squaredRadial a b t)⁻¹) := by
    funext t
    unfold reciprocalRadial squaredRadial a b
    congr 1
    simp [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      pow_two]
    ring
  have hV : (fun t : ℝ => reciprocalRadial c (z + t • Complex.I)) =
      (fun t => (squaredRadial b a t)⁻¹) := by
    funext t
    unfold reciprocalRadial squaredRadial a b
    congr 1
    simp [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      pow_two]
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change 0 < (iteratedFDeriv ℝ 2 (reciprocalRadial c) z) ![1, 1] +
    (iteratedFDeriv ℝ 2 (reciprocalRadial c) z) ![Complex.I, Complex.I]
  rw [← second_deriv_affineLine {c}ᶜ isClosed_singleton.isOpen_compl (reciprocalRadial_smooth c) hz 1,
    ← second_deriv_affineLine {c}ᶜ isClosed_singleton.isOpen_compl (reciprocalRadial_smooth c) hz Complex.I,
    hH, hV, second_deriv_radial_reciprocal a b hq.ne',
    second_deriv_radial_reciprocal b a (by simpa only [add_comm] using hq.ne')]
  rw [add_comm (b ^ 2) (a ^ 2), ← add_div]
  apply div_pos _ (pow_pos hq _)
  linarith only [hq]

end WP.Analysis
