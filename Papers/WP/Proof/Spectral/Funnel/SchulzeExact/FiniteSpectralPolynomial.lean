import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Targets
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Support

/-! Analyticity and the initial normalization of the actual small-spectrum
polynomial follow from finiteness and nonnegativity of the original operator. -/

noncomputable section
namespace WP.V5.Spectral.SchulzeExact
open Set WP.V5.Spectral.ModelZeta WP.V5.Task2.CriticalMoving
open scoped NNReal

private theorem finite_spectral_polynomial
    (F : NormalSourceFamily) (hFinite : fullSmallSpectrumFinite F) (s : ℝ≥0) :
    let := F.discrete s
    let := F.free s
    let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    ∀ z : ℂ, fullSmallSpectralPolynomial F s z =
      ∏ t ∈ (hFinite s).1.toFinset, ((t : ℂ) - z * (1 - z)) ^
        Module.finrank ℂ (PartialSpectral.eigenspace A t) := by
  dsimp only
  intro z
  classical
  letI := F.discrete s
  letI := F.free s
  let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
  simp only [fullSmallSpectralPolynomial]
  rw [finprod_eq_prod_of_mulSupport_subset (s := (hFinite s).1.toFinset) _]
  · apply Finset.prod_congr rfl
    intro t ht
    have hh := (hFinite s).1.mem_toFinset.mp ht
    change PartialSpectral.IsEigenvalue A t ∧ t < 1 / 4 at hh
    rw [ite_eq_left hh]
  · intro t ht
    exact (hFinite s).1.mem_toFinset.mpr (by
      by_contra h
      exact ht (if_neg h))

theorem fullSmallSpectralPolynomial_analytic
    (F : NormalSourceFamily) (hFinite : fullSmallSpectrumFinite F) (s : ℝ≥0) :
    AnalyticOnNhd ℂ (fullSmallSpectralPolynomial F s) univ := by
  letI := F.discrete s
  letI := F.free s
  let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
  have he : fullSmallSpectralPolynomial F s = fun z =>
      ∏ t ∈ (hFinite s).1.toFinset, ((t : ℂ) - z * (1 - z)) ^
        Module.finrank ℂ (PartialSpectral.eigenspace A t) :=
    funext (finite_spectral_polynomial F hFinite s)
  rw [he]
  let factor (t : ℝ) (z : ℂ) :=
    ((t : ℂ) - z*(1-z)) ^ Module.finrank ℂ (PartialSpectral.eigenspace A t)
  have hd (t : ℝ) : Differentiable ℂ (factor t) := by dsimp only [factor]; fun_prop
  exact (Differentiable.fun_finsetProd (f := factor) (u := (hFinite s).1.toFinset)
    (fun t _ => hd t)).differentiableOn.analyticOnNhd isOpen_univ

theorem fullSmallSpectralPolynomial_nonzero_on_initial_domain
    (F : NormalSourceFamily) (hFinite : fullSmallSpectrumFinite F) (s : ℝ≥0)
    (z : ℂ) (hz : z ∈ rightHalfPlane 1) : fullSmallSpectralPolynomial F s z ≠ 0 := by
  letI := F.discrete s
  letI := F.free s
  let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
  rw [finite_spectral_polynomial F hFinite s]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro he
  have hEig : PartialSpectral.IsEigenvalue A t := ((hFinite s).1.mem_toFinset.mp ht).1
  have ht₀ : 0 ≤ t := by
    by_contra h
    exact hEig (WP.V5.Stage1.RegularizedHeat.SignedIntegrals.negative_eigenspace_eq_bot A
      (ActualOperator.actual_laplacian_nonnegative (sourceGroup s) (F.graph s)) t (lt_of_not_ge h))
  have him := congrArg Complex.im he
  have hzre : 1 < z.re := hz
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
    Complex.one_re, Complex.one_im, zero_sub] at him
  have hzIm : z.im = 0 := by
    have hh : (1 - 2 * z.re) * z.im = 0 := by linarith only [him]
    exact (mul_eq_zero.mp hh).resolve_left (by linarith only [hzre])
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, hzIm, mul_zero, sub_zero] at hre
  rw [hre] at ht₀
  exact (not_lt_of_ge ht₀) (mul_neg_of_pos_of_neg (by linarith only [hzre]) (by linarith only [hzre]))

end WP.V5.Spectral.SchulzeExact
