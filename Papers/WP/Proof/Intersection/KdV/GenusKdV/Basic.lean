import Papers.WP.Proof.Intersection.KdV.GenusKdV.Support
import Papers.WP.Proof.Intersection.KdV.GenusSelector

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The genus component of the actual constructed formal tau potential. -/
def tauPsi (g : ℕ) (L : List ℤ) : ℝ := genusPart tauCorrelator g L

theorem tauPsi_eq_of_dimension (g : ℕ) (L : List ℤ)
    (hdim : L.sum=3*(g:ℤ)-3+L.length) : tauPsi g L=tauCorrelator L :=
  genusPart_eq_of_dimension tauCorrelator tauCorrelator_support g L hdim

theorem tauPsi_vanish (g : ℕ) (L : List ℤ)
    (h : ¬WP.Stable g L.length ∨ (∃ k ∈ L, k<0) ∨
      L.sum≠3*(g:ℤ)-3+L.length) : tauPsi g L=0 := by
  rcases h with hs | hn | hd
  · simp [tauPsi, genusPart, hs]
  · exact genusPart_of_zero tauCorrelator g L (tauCorrelator_neg_label L hn)
  · simp [tauPsi, genusPart, hd]

theorem tauPsi_symmetry (g : ℕ) (L M : List ℤ) (hp : L.Perm M) :
    tauPsi g L=tauPsi g M := by
  simp only [tauPsi, genusPart, hp.length_eq, hp.sum_eq, tauCorrelator_perm hp]

@[simp] theorem tauPsi_base_zero : tauPsi 0 [0,0,0]=1 := by
  rw [tauPsi_eq_of_dimension 0 _ (by norm_num), tauCorrelator_base_zero]

@[simp] theorem tauPsi_base_one : tauPsi 1 [1]=1/24 := by
  rw [tauPsi_eq_of_dimension 1 _ (by norm_num), tauCorrelator_base_one]

theorem tauPsi_sum_product (g : ℕ) (A B : List ℤ)
    (hdim : A.sum+B.sum=3*(g:ℤ)-6+A.length+B.length) :
    tauCorrelator A*tauCorrelator B =
      ∑ j ∈ Finset.range (g+1), tauPsi j A*tauPsi (g-j) B :=
  genusPart_sum_product tauCorrelator tauCorrelator_support g A B hdim

end WP.Analysis.DifferentialPolynomials
