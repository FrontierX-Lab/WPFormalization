import Papers.WP.Proof.Tight.SeparatingGamma
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableGenusGamma
open Finset
open scoped BigOperators

/-- Encode a finite ordered complexity-deficit vector in the canonical
finsupp-antidiagonal used by the proved Gamma convolution. -/
def encodeVector (w : ℕ) (q : Fin w → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range w) (fun j => if h : j < w then q ⟨j,h⟩ else 0) (by
    intro j hj
    by_contra h
    have hlt : ¬ j < w := by simpa only [mem_range] using h
    simp only [dite_eq_right hlt,ne_eq,not_true_eq_false] at hj)

@[simp] lemma encodeVector_apply (w : ℕ) (q : Fin w → ℕ) (i : Fin w) :
    encodeVector w q i.val = q i := by
  simp only [encodeVector,Finsupp.onFinset_apply,dite_eq_left i.isLt]

lemma encodeVector_support (w : ℕ) (q : Fin w → ℕ) :
    (encodeVector w q).support ⊆ range w := by
  simp only [encodeVector,Finsupp.support_onFinset]
  exact filter_subset _ _

lemma encodeVector_sum (w : ℕ) (q : Fin w → ℕ) :
    (∑ j ∈ range w, encodeVector w q j) = ∑ i, q i := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  exact encodeVector_apply w q i

lemma encodeVector_prod {M : Type*} [CommMonoid M]
    (w : ℕ) (q : Fin w → ℕ) (f : ℕ → M) :
    (∏ j ∈ range w, f (encodeVector w q j)) = ∏ i, f (q i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [encodeVector_apply]

lemma encodeVector_injective (w : ℕ) : Function.Injective (encodeVector w) := by
  intro q r he
  funext i
  have hi := congrArg (fun f : ℕ →₀ ℕ => f i.val) he
  simpa only [encodeVector_apply] using hi

lemma encodeVector_mem_antidiagonal (w : ℕ) (q : Fin w → ℕ) (N : ℕ)
    (hq : ∑ i, q i = N) : encodeVector w q ∈ finsuppAntidiag (range w) N := by
  exact mem_finsuppAntidiag.mpr ⟨by rw [encodeVector_sum,hq],encodeVector_support w q⟩

end WP.V5.Stage1.StableGenusGamma
