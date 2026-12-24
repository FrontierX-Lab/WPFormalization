import Papers.WP.Proof.Spectral.OperatorFormCore.RealSpectrumReciprocal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SmallSpectralPoleFactor
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets

/-! The actual reduced spectral branch belongs to the compact interval
below four fifths in the shifted inverse variable. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Apart from the true isolated small eigenvalue, the bounded shifted inverse
has spectrum at or below four fifths, including its possible zero endpoint. -/
theorem shiftedInverse_spectrum_subset_quarter_or_pole
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ + R y = y)
    (hLeft : ∀ y : A.domain, R (A y + (y : V)) = (y : V))
    (v : ℝ) (hEssential : essentialRealSpectrum A ⊆ Ici (1 / 4))
    (hSmall : ∀ t : ℝ, t < 1 / 4 → IsEigenvalue A t → t = v) :
    spectrum ℝ R ⊆ Iic (4 / 5 : ℝ) ∪ {(v + 1)⁻¹} := by
  intro x hx
  by_cases hq : x ≤ (4 / 5 : ℝ)
  · exact Or.inl hq
  have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 4 / 5).trans (lt_of_not_ge hq)
  let t := x⁻¹ - 1
  have hq' : t < 1 / 4 := by
    have h : x⁻¹ < (5 / 4 : ℝ) := by
      rw [inv_eq_one_div, div_lt_iff₀ hx₀]
      linarith only [lt_of_not_ge hq]
    change x⁻¹ - 1 < (1 / 4 : ℝ)
    linarith only [h]
  have hte : t ∉ essentialRealSpectrum A := fun ht => (not_le_of_gt hq') (hEssential ht)
  have htEq : t + 1 = x⁻¹ := by dsimp [t]; ring
  have htr : t ∈ realSpectrum A := by
    apply (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft t
      (by rw [htEq]; exact inv_ne_zero hx₀.ne')).mpr
    rwa [htEq, inv_inv]
  have ht := hSmall t hq'
    ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hte).mp htr).1
  right
  change x = (v + 1)⁻¹
  rw [← ht, htEq, inv_inv]

/-- The spectral parameter of the original right half-plane never vanishes
on the clamped continuous branch of the shifted inverse. -/
theorem quarter_clamped_resolvent_denominator_ne (z : ℂ)
    (hz : z ∈ rightHalfPlane (1 / 2)) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 4 / 5) :
    1 - (z * (1 - z) + 1) * (x : ℂ) ≠ 0 := by
  intro h
  have hxn : x ≠ 0 := fun hx => by simp [hx] at h
  have hxp := lt_of_le_of_ne hx₀ hxn.symm
  let w := z * (1 - z)
  have hw : (w + 1) * (x : ℂ) = 1 := by
    exact (sub_eq_zero.mp h).symm
  have him := congrArg Complex.im hw
  have hIm : w.im = 0 := by
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      Complex.one_im] at him
    have hi := (mul_eq_zero.mp him).resolve_right hxn
    simpa only [Complex.add_im, Complex.one_im, add_zero] using hi
  have hlt : w.re < 1 / 4 := right_real_spectral_parameter_lt_quarter z hz
    ((right_spectral_parameter_real_iff z hz).mp hIm)
  have hr := congrArg Complex.re hw
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
    Complex.add_re, Complex.one_re] at hr
  have hle : (5 / 4 : ℝ) * x ≤ 1 := by linarith only [hx₁]
  have hstrict := mul_lt_mul_of_pos_right (show w.re + 1 < 5 / 4 by linarith) hxp
  rw [hr] at hstrict
  exact (not_lt_of_ge hle) hstrict

end WP.V5.Spectral.SchulzeExact
