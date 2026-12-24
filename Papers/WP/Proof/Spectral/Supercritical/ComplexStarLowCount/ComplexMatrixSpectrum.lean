import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.SourceRates

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix
open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Scalar extension of the original real matrix, with no new spectral data. -/
def complexMatrix (A : Matrix n n ℝ) : Matrix n n ℂ := A.map Complex.ofReal

omit [Fintype n] [DecidableEq n] in
lemma complexMatrix_hermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (complexMatrix A).IsHermitian :=
  hA.map Complex.ofReal (by intro x; simp)

/-- Algebraic multiplicities are unchanged by the actual scalar extension. -/
lemma complexMatrix_eigenvalue_multiset {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    univ.val.map (complexMatrix_hermitian hA).eigenvalues =
      univ.val.map hA.eigenvalues := by
  have hr := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (f := Complex.ofRealHom) Complex.ofReal_injective
    (Polynomial.splits_iff_card_roots.mp hA.splits_charpoly)
  have he : A.charpoly.roots.map Complex.ofReal = (complexMatrix A).charpoly.roots := by
    change A.charpoly.roots.map Complex.ofRealHom = (A.map Complex.ofRealHom).charpoly.roots
    rw [Matrix.charpoly_map]
    exact hr
  have hh := congrArg (Multiset.map Complex.re) he
  simpa [hA.roots_charpoly_eq_eigenvalues,
    (complexMatrix_hermitian hA).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def] using hh.symm

lemma complexMatrix_low_count {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : ℝ) :
    (univ.filter fun i => (complexMatrix_hermitian hA).eigenvalues i ≤ u).card =
      (univ.filter fun i => hA.eigenvalues i ≤ u).card := by
  classical
  have hh := congrArg (fun s : Multiset ℝ => (s.filter (fun a => a ≤ u)).card)
    (complexMatrix_eigenvalue_multiset hA)
  simpa [Multiset.filter_map, Multiset.card_map, Finset.filter] using hh

lemma complex_matrix_coordinates_action {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) (i : n) :
    hA.eigenvectorBasis.repr (Matrix.toEuclideanLin A x) i =
      (hA.eigenvalues i : ℂ) * hA.eigenvectorBasis.repr x i := by
  let b := hA.eigenvectorBasis
  let T := Matrix.toEuclideanLin A
  have hTb (j : n) : T (b j) = (hA.eigenvalues j : ℂ) • b j := by
    apply PiLp.ext
    intro k
    exact congrFun (hA.mulVec_eigenvectorBasis j) k
  have hTx : T x = ∑ j : n, (b.repr x j * (hA.eigenvalues j : ℂ)) • b j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp only [map_smul, hTb, smul_smul]
  change b.repr (T x) i = (hA.eigenvalues i : ℂ) * b.repr x i
  rw [hTx]
  simp [map_sum, OrthonormalBasis.repr_self, mul_comm, Pi.single_apply]

lemma complex_matrix_energy_coordinates {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    (inner ℂ x (Matrix.toEuclideanLin A x)).re =
      ∑ i : n, hA.eigenvalues i * ‖hA.eigenvectorBasis.repr x i‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.inner_map_map x (Matrix.toEuclideanLin A x),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, complex_matrix_coordinates_action]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma complex_matrix_norm_coordinates {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ∑ i : n, ‖hA.eigenvectorBasis.repr x i‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map x, EuclideanSpace.norm_sq_eq]

end WP.V5.Spectral.ComplexStar
