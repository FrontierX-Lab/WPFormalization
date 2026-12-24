import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExtraction

/-! Uniqueness of an odd polynomial from its positive-length samples at a fixed arity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

variable {g n : ℕ} {f k : List ℝ → ℝ}

/-- Finite support of the sampled coefficients and reconstruction in odd divided powers. -/
def OddPolynomial (n : ℕ) (f : List ℝ → ℝ) : Prop :=
  ∃ I : Finset (List ℕ), (∀ d ∈ I, d.length = n) ∧
    ∀ J : Finset (List ℕ), I ⊆ J → (∀ d ∈ J, d.length = n) →
      ∀ L : List ℝ, L.length = n → f L = ∑ d ∈ J, extract d f * block d L

theorem OddPolynomial.ext (hf : OddPolynomial n f) (hk : OddPolynomial n k)
    (h : ∀ d : List ℕ, d.length = n → extract d f = extract d k)
    (L : List ℝ) (hl : L.length = n) : f L = k L := by
  obtain ⟨I, hi, hi'⟩ := hf
  obtain ⟨J, hj, hj'⟩ := hk
  have hu : ∀ d ∈ I ∪ J, d.length = n :=
    fun d hd => (Finset.mem_union.mp hd).elim (hi d) (hj d)
  rw [hi' _ Finset.subset_union_left hu L hl, hj' _ Finset.subset_union_right hu L hl]
  exact Finset.sum_congr rfl fun d hd => by rw [h d (hu d hd)]

theorem OddPolynomial.congr (hf : OddPolynomial n f)
    (h : ∀ L : List ℝ, L.length = n → f L = k L) : OddPolynomial n k := by
  obtain ⟨I, hi, hi'⟩ := hf
  refine ⟨I, hi, fun J hJ hj L hl => ?_⟩
  rw [← h L hl, hi' J hJ hj L hl]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [extract_congr d (f := f) (a := k) fun M hm _ => h M (hm.trans (hj d hd))]

theorem odd_block {e : List ℕ} (he : e.length = n) : OddPolynomial n (block e) := by
  refine ⟨{e}, by simpa, fun J hJ hj L _ => ?_⟩
  rw [Finset.sum_eq_single_of_mem e (hJ (Finset.mem_singleton_self _))]
  · simp [extract_block e e rfl]
  · intro d hd hne
    simp [extract_block d e (he.trans (hj d hd).symm), Ne.symm hne]

theorem odd_zero (n : ℕ) : OddPolynomial n (fun _ => 0) := by
  refine ⟨∅, by simp, fun J _ _ L _ => ?_⟩
  change (0 : ℝ) = ∑ d ∈ J, extract d 0 * block d L
  simp

theorem OddPolynomial.add (hf : OddPolynomial n f) (hk : OddPolynomial n k) :
    OddPolynomial n (fun L => f L + k L) := by
  obtain ⟨I, hi, hi'⟩ := hf
  obtain ⟨K, hk, hk'⟩ := hk
  refine ⟨I ∪ K, fun d hd => (Finset.mem_union.mp hd).elim (hi d) (hk d),
    fun J hJ hj L hl => ?_⟩
  dsimp only
  rw [hi' J (Finset.subset_union_left.trans hJ) hj L hl,
    hk' J (Finset.subset_union_right.trans hJ) hj L hl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← add_mul, ← map_add]
  rfl

theorem OddPolynomial.scale (hf : OddPolynomial n f) (r : ℝ) :
    OddPolynomial n (fun L => r * f L) := by
  obtain ⟨I, hi, hi'⟩ := hf
  refine ⟨I, hi, fun J hJ hj L hl => ?_⟩
  dsimp only
  rw [hi' J hJ hj L hl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [extract_const, mul_assoc]

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
