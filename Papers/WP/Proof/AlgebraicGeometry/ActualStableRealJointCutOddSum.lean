import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOddBasis

/-! Closure under finite sums and the compact intersection polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem odd_sum {ι : Type} (I : Finset ι) (F : ι → List ℝ → ℝ)
    (h : ∀ i ∈ I, OddPolynomial n (F i)) : OddPolynomial n (fun L => ∑ i ∈ I, F i L) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using odd_zero n
  | @insert a I ha ih =>
    have h₁ := h a (Finset.mem_insert_self a I)
    have h₂ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h₁.add h₂

theorem OddPolynomial.of_sum {ι : Type} (I : Finset ι) (c : ι → ℝ) (d : ι → Fin n → ℕ)
    (h : ∀ L : Fin n → ℝ, f (List.ofFn L) = ∑ i ∈ I, c i * oddProduct (d i) L) :
    OddPolynomial n f := by
  refine (odd_sum I (fun i L => c i * block (List.ofFn (d i)) L)
    (fun i _ => (odd_block List.length_ofFn).scale _)).congr ?_
  intro L hl
  subst n
  have he := h L.get
  simp only [oddProduct_block, List.ofFn_get] at he
  exact he.symm

theorem odd_lifted (g n : ℕ) : OddPolynomial n (lifted g) := by
  refine (odd_sum (WP.degreeTuples g n) (fun d L => coeff g d * block (List.ofFn d) L)
    (fun d _ => (odd_block List.length_ofFn).scale _)).congr ?_
  intro L hl
  rw [lifted_blocks, hl]

theorem OddPolynomial.cons (hf : OddPolynomial n f) (a : ℕ) :
    OddPolynomial (n + 1) (fun L => D a L.head! * f L.tail) := by
  obtain ⟨I, hi, hi'⟩ := hf
  refine (odd_sum I (fun d L => extract d f * block (a :: d) L)
    (fun d hd => (odd_block (by simp [hi d hd])).scale _)).congr ?_
  rintro (_ | ⟨x,L⟩) hl
  · simp at hl
  have h : L.length = n := by simpa using hl
  change _ = D a x * f L
  rw [hi' I (Finset.Subset.refl I) hi L h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [block_cons, mul_left_comm]

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
