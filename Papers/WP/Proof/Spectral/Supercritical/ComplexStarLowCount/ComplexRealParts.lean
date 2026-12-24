import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexMatrixSpectrum

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix
open scoped InnerProductSpace
variable {n : Type*} [Fintype n]

/-- Genuine coordinate projections, used only to prove scalar-extension identities. -/
def realCoordinates (x : EuclideanSpace ℂ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => (x i).re)

def imagCoordinates (x : EuclideanSpace ℂ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => (x i).im)

lemma complex_norm_real_imag (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ‖realCoordinates x‖ ^ 2 + ‖imagCoordinates x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ‖x i‖ ^ 2) = (∑ i, (x i).re ^ 2) + ∑ i, (x i).im ^ 2
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, sum_add_distrib]

lemma complex_matrix_energy_real_imag [DecidableEq n] (A : Matrix n n ℝ) (x : EuclideanSpace ℂ n) :
    (inner ℂ x (Matrix.toEuclideanLin (complexMatrix A) x)).re =
      inner ℝ (realCoordinates x) (Matrix.toEuclideanLin A (realCoordinates x)) +
      inner ℝ (imagCoordinates x) (Matrix.toEuclideanLin A (imagCoordinates x)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct]
  change (∑ i, ((complexMatrix A) *ᵥ x.ofLp) i * star (x i)).re =
    (∑ i, (A *ᵥ (realCoordinates x).ofLp) i * realCoordinates x i) +
      ∑ i, (A *ᵥ (imagCoordinates x).ofLp) i * imagCoordinates x i
  simp only [Complex.re_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change ((∑ j, (A i j : ℂ) * x j) * star (x i)).re =
    (∑ j, A i j * (x j).re) * (x i).re + (∑ j, A i j * (x j).im) * (x i).im
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re, Complex.conj_im]
  ring

end WP.V5.Spectral.ComplexStar
