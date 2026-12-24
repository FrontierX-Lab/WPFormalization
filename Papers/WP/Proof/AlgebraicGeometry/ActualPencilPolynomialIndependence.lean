import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProductTable
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Module

/-! Independence over the two-variable polynomial ring follows from the
graded basis, with distinct degrees separated by the direct sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


private def tag (d : ι → ℕ) (x : ι × (Bool →₀ ℕ)) : Σ n : ℕ, Monomial d n :=
  ⟨d x.1 + x.2 false + x.2 true, Monomial.mk (x.1, x.2 false) (by simp)⟩

private theorem tag_injective (d : ι → ℕ) : Function.Injective (tag d) := by
  intro x y h
  have hi := congrArg (fun z : Σ n, Monomial d n => z.2.val) h
  have hd := congrArg Sigma.fst h
  change (x.1, x.2 false) = (y.1, y.2 false) at hi
  change d x.1 + x.2 false + x.2 true = d y.1 + y.2 false + y.2 true at hd
  obtain ⟨hi, hf⟩ := Prod.mk.inj hi
  rw [hi, hf] at hd
  exact Prod.ext hi (Finsupp.ext fun b => by cases b <;> [exact hf; exact Nat.add_left_cancel hd])

variable [GradedAlgebra G]

theorem independent : LinearIndependent K
    (fun x : ι × (Bool →₀ ℕ) => B.v x.1 * s ^ x.2 false * t ^ x.2 true) := by
  have h := ((DirectSum.Decomposition.isInternal G).collectedBasis B.basis).linearIndependent
  rw [DirectSum.IsInternal.collectedBasis_coe] at h
  convert h.comp (tag d) (tag_injective d) using 1
  funext x
  simp [tag, B.apply]

def evalPair (s t : A) : MvPolynomial Bool K →ₐ[K] A :=
  aeval (fun b => if b then t else s)

theorem expansion (a : A) (p : MvPolynomial Bool K) :
    evalPair s t p * a = ∑ e ∈ p.support, p.coeff e • (a * s ^ e false * t ^ e true) := by
  conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [evalPair, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool,
    Algebra.smul_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ac_rfl

theorem separates [Fintype ι] (p : ι → MvPolynomial Bool K)
    (h : ∑ i, evalPair s t (p i) * B.v i = 0) (i : ι) : p i = 0 := by
  classical
  let U : Finset (ι × (Bool →₀ ℕ)) := Finset.univ ×ˢ Finset.univ.biUnion (fun j => (p j).support)
  let r (x : ι × (Bool →₀ ℕ)) := (p x.1).coeff x.2
  have hs : ∑ x ∈ U, r x • (B.v x.1 * s ^ x.2 false * t ^ x.2 true) = 0 := by
    rw [← h, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expansion]
    symm
    exact Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun j => (p j).support) (Finset.mem_univ j))
      fun e _ he => by simp [notMem_support_iff.mp he]
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ (p i).support
  · exact linearIndependent_iff'.mp B.independent U r hs (i,e)
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
  · exact notMem_support_iff.mp he

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
