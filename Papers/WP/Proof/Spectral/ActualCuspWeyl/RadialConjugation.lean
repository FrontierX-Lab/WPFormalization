import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff Topology Laplacian

namespace WP.Analysis

/-- A real power of the height times a profile in logarithmic height. -/
def logHeightProfile (p : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  Real.exp (p * Real.log y) • f (Real.log y)

private theorem logHeightProfile_contDiffOn (p : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (logHeightProfile p f) (Ioi (0 : ℝ)) := by
  have hd : ContDiffOn ℝ 2 Real.log (Ioi (0 : ℝ)) := by
    intro y hy
    exact (contDiffAt_id.log (ne_of_gt hy)).contDiffWithinAt
  exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hd)).smul (hf.comp_contDiffOn hd)

private theorem hasDerivAt_logHeightProfile (p : ℝ) {f : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hf : DifferentiableAt ℝ f (Real.log y)) :
    HasDerivAt (logHeightProfile p f)
      (logHeightProfile (p - 1) (fun t => p • f t + deriv f t) y) y := by
  have hl := Real.hasDerivAt_log hy.ne'
  have hE : HasDerivAt (fun x => Real.exp (p * Real.log x))
      (Real.exp (p * Real.log y) * (p * y⁻¹)) y := by
    have he := (Real.hasDerivAt_exp (p * Real.log y)).comp y (hl.const_mul p)
    simpa only [Function.comp_def] using he
  have hF : HasDerivAt (fun x => f (Real.log x)) (y⁻¹ • deriv f (Real.log y)) y :=
    hf.hasDerivAt.scomp y hl
  have hPow : Real.exp ((p - 1) * Real.log y) = Real.exp (p * Real.log y) * y⁻¹ := by
    rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hy, div_eq_mul_inv]
  have hd := hE.smul hF
  change HasDerivAt (logHeightProfile p f) _ y at hd
  convert hd using 1
  dsimp only [logHeightProfile]
  rw [hPow]
  simp only [smul_add, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The radial one-dimensional hyperbolic operator is the flat negative
second derivative plus one quarter after multiplying by the square root of height. -/
theorem logHeightProfile_positive_radial_laplacian {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {y : ℝ} (hy : 0 < y) :
    -(y ^ 2) • iteratedDeriv 2 (logHeightProfile (1 / 2) f) y =
      logHeightProfile (1 / 2) (fun t => (1 / 4 : ℝ) • f t - iteratedDeriv 2 f t) y := by
  let p : ℝ := 1 / 2
  let g (t : ℝ) := p • f t + deriv f t
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hfD := hf.differentiable (by norm_num)
  have hf1D := hf1.differentiable (by norm_num)
  have hG (t : ℝ) : HasDerivAt g (p • deriv f t + deriv (deriv f) t) t :=
    ((hfD t).hasDerivAt.const_smul p).add (hf1D t).hasDerivAt
  have hFirst : deriv (logHeightProfile p f) =ᶠ[𝓝 y] logHeightProfile (p - 1) g := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
    exact (hasDerivAt_logHeightProfile p hs (hfD _)).deriv
  have hSecond : deriv (deriv (logHeightProfile p f)) y =
      logHeightProfile (p - 1 - 1) (fun t => (p - 1) • g t + deriv g t) y :=
    hFirst.deriv_eq.trans (hasDerivAt_logHeightProfile (p - 1) hy
      (hG (Real.log y)).differentiableAt).deriv
  have hAbsorb : y ^ 2 * Real.exp ((p - 1 - 1) * Real.log y) = Real.exp (p * Real.log y) := by
    have hS : y ^ 2 = Real.exp (2 * Real.log y) := by
      rw [two_mul, Real.exp_add, Real.exp_log hy, pow_two]
    rw [hS, ← Real.exp_add]
    congr 1
    ring
  have hTwo (F : ℝ → ℂ) (t : ℝ) : iteratedDeriv 2 F t = deriv (deriv F) t := by
    rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
  change -(y ^ 2) • iteratedDeriv 2 (logHeightProfile p f) y = _
  rw [hTwo (logHeightProfile p f), hSecond]
  change -(y ^ 2) • (Real.exp ((p - 1 - 1) * Real.log y) •
      ((p - 1) • g (Real.log y) + deriv g (Real.log y))) =
    Real.exp ((1 / 2 : ℝ) * Real.log y) •
      ((1 / 4 : ℝ) • f (Real.log y) - iteratedDeriv 2 f (Real.log y))
  rw [smul_smul, neg_mul, hAbsorb, (hG (Real.log y)).deriv]
  simp only [hTwo, p, g, smul_add, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Restrict the flat planar Laplacian to functions of the imaginary coordinate
and retain the literal Euclidean Laplacian of that same plane. -/
theorem laplacian_heightProfile {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Ioi (0 : ℝ)))
    (z : ℂ) (hz : 0 < z.im) :
    Laplacian.laplacian (fun w : ℂ => f w.im) z = iteratedDeriv 2 f z.im := by
  let l := Complex.imCLM
  let U := l ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_Ioi.preimage l.continuous
  have hzU : z ∈ U := hz
  have hDiff : ContDiffOn ℝ 2 (f ∘ l) U := hf.comp l.contDiff.contDiffOn (fun _ h => h)
  have hd := l.iteratedFDerivWithin_comp_right hf isOpen_Ioi.uniqueDiffOn hU.uniqueDiffOn hzU
    (le_rfl : (2 : ℕ∞ω) ≤ 2)
  change Laplacian.laplacian (f ∘ l) z = _
  simp only [laplacian_eq_iteratedFDeriv_complexPlane]
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hDiff z hzU).contDiffAt (hU.mem_nhds hzU)) hzU, hd]
  let D := iteratedFDerivWithin ℝ 2 f (Ioi (0 : ℝ)) z.im
  have h0 : (fun i : Fin 2 => l ((![1, 1] : Fin 2 → ℂ) i)) = 0 := by
    funext i
    fin_cases i <;> simp [l]
  have h1 : (fun i : Fin 2 => l ((![Complex.I, Complex.I] : Fin 2 → ℂ) i)) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [l]
  change D (fun i => l ((![1,1] : Fin 2 → ℂ) i)) +
    D (fun i => l ((![Complex.I,Complex.I] : Fin 2 → ℂ) i)) = _
  rw [h0, h1, ContinuousMultilinearMap.map_zero, zero_add,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin]
  have hY : z.im ∈ Ioi (0 : ℝ) := hz
  have hs : ContDiffAt ℝ 2 f z.im := (hf _ hY).contDiffAt (isOpen_Ioi.mem_nhds hY)
  exact iteratedDerivWithin_eq_iteratedDeriv (s := Ioi (0 : ℝ)) isOpen_Ioi.uniqueDiffOn hs hY

/-- Conjugation of the exact hyperbolic Laplacian expression on any radial
profile in the original upper-half-plane coordinate. -/
theorem logHeightProfile_hyperbolic_laplacian {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (z : ℂ) (hz : 0 < z.im) :
    -(z.im ^ 2) • Laplacian.laplacian (fun w : ℂ => logHeightProfile (1 / 2) f w.im) z =
      logHeightProfile (1 / 2) (fun t => (1 / 4 : ℝ) • f t - iteratedDeriv 2 f t) z.im := by
  rw [laplacian_heightProfile (logHeightProfile_contDiffOn _ hf) z hz,
    logHeightProfile_positive_radial_laplacian hf hz]

end WP.Analysis
