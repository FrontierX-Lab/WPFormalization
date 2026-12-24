import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSum

/-! The product of the actual ideals of pairwise disjoint sections is
their common vanishing ideal on the original curve. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X : Scheme.{0}} {ι : Type}

private theorem ideal_finset_prod (I : ι → X.IdealSheafData) (U : X.affineOpens)
    (s : Finset ι) : (∏ i ∈ s, I i).ideal U = ∏ i ∈ s, (I i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi generated => simp [Finset.prod_insert hi, generated]

variable [Fintype ι]

/-- Disjoint images of actual closed immersions give the same whole ideal
whether one takes the marking product or the common vanishing ideal. -/
theorem actualDisjointClosedMarkingIdeals_prod_eq_iInf
    (s : ι → (S ⟶ X)) (hs : ∀ i, IsClosedImmersion (s i))
    (hD : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    (∏ i, (s i).ker) = ⨅ i, (s i).ker := by
  classical
  apply Scheme.IdealSheafData.ext
  funext U
  rw [ideal_finset_prod, ideal_iInf, iInf_apply]
  have hC : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => IsCoprime ((s i).ker.ideal U) ((s j).ker.ideal U)) := by
    intro i _ j _ hij
    let : IsClosedImmersion (s i) := hs i
    let : IsClosedImmersion (s j) := hs j
    have hSi : ((s i).ker.support : Set X) = Set.range (s i) := by
      rw [Scheme.Hom.support_ker, (s i).isClosedEmbedding.isClosed_range.closure_eq]
    have hSj : ((s j).ker.support : Set X) = Set.range (s j) := by
      rw [Scheme.Hom.support_ker, (s j).isClosedEmbedding.isClosed_range.closure_eq]
    have hS : (s i).ker.support ⊓ (s j).ker.support = ⊥ := by
      apply SetLike.coe_injective
      change ((s i).ker.support : Set X) ∩ ((s j).ker.support : Set X) = ∅
      rw [hSi, hSj]
      exact Set.disjoint_iff_inter_eq_empty.mp (hD hij)
    have hJ : (s i).ker ⊔ (s j).ker = ⊤ := by
      rw [← support_eq_bot_iff, support_sup]
      exact hS
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have hEval := congrArg (fun J : X.IdealSheafData => J.ideal U) hJ
    exact hEval
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime hC

/-- The actual canonical logarithmic twist's marking divisor therefore
uses exactly the common vanishing ideal of its own ordered sections. -/
theorem actualStableMarkingDivisorIdeal_eq_iInf {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) :
    actualStableMarkingDivisorIdeal F = ⨅ i, (F.prestable.marks i).ker := by
  exact actualDisjointClosedMarkingIdeals_prod_eq_iInf F.prestable.marks
    (stableMarked_section_isClosedImmersion F) F.prestable.disjoint

end WP.AlgebraicGeometry.MarkedCurves
