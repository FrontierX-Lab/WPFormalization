import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.ContinuousMap.Basic

/-! The underlying topological space of a finite closed union is the
pushout through its actual intersection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem closedCover_topological_isPushout {W A B X : TopCat}
    (k : W ⟶ A) (l : W ⟶ B) (i : A ⟶ X) (j : B ⟶ X)
    (square : k ≫ i = l ≫ j) (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (cover : Set.range i ∪ Set.range j = Set.univ)
    (intersection : ∀ a b, i a = j b → ∃ w, k w = a ∧ l w = b) :
    IsPushout k l i j := by
  let f : C(A ⊕ B, X) :=
    ⟨Sum.elim i j, continuous_sum_dom.2 ⟨i.hom.continuous, j.hom.continuous⟩⟩
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ Set.range i ∪ Set.range j := cover.symm ▸ Set.mem_univ x
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  have hquot : IsQuotientMap f :=
    (isClosedMap_sumElim.2 ⟨hi.isClosedMap, hj.isClosedMap⟩).isQuotientMap
      f.continuous hsurj
  have compat (Q : PushoutCocone k l) :
      Function.FactorsThrough (Sum.elim Q.inl Q.inr) f := by
    have hCross (a : A) (b : B) (h : i a = j b) : Q.inl a = Q.inr b := by
      obtain ⟨w, rfl, rfl⟩ := intersection a b h
      exact congrArg (fun m : W ⟶ Q.pt => m w) Q.condition
    rintro (a | b) (c | d) h
    · exact congrArg Q.inl (hi.injective h)
    · exact hCross a d h
    · exact (hCross c b h.symm).symm
    · exact congrArg Q.inr (hj.injective h)
  let g (Q : PushoutCocone k l) : C(A ⊕ B, Q.pt) :=
    ⟨Sum.elim Q.inl Q.inr, continuous_sum_dom.2 ⟨Q.inl.hom.continuous, Q.inr.hom.continuous⟩⟩
  let desc (Q : PushoutCocone k l) : X ⟶ Q.pt :=
    TopCat.ofHom (hquot.lift (f := f) (g Q) (compat Q))
  have fac (Q : PushoutCocone k l) (a : A ⊕ B) : desc Q (f a) = g Q a :=
    congrArg (fun m : C(A ⊕ B, Q.pt) => m a) (hquot.lift_comp (g Q) (compat Q))
  refine IsPushout.of_isColimit' ⟨square⟩ (PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_)
  · intro Q
    ext a
    exact fac Q (Sum.inl a)
  · intro Q
    ext b
    exact fac Q (Sum.inr b)
  · intro Q m hi' hj'
    ext x
    obtain ⟨a | b, rfl⟩ := hsurj x
    · exact (congrArg (fun d : A ⟶ Q.pt => d a) hi').trans (fac Q (Sum.inl a)).symm
    · exact (congrArg (fun d : B ⟶ Q.pt => d b) hj').trans (fac Q (Sum.inr b)).symm

/-- The underlying topological space of a union of the two actual closed
subschemes is the pushout through the closed subscheme defined by their sum. -/
theorem closedUnion_subscheme_topological_isPushout {X : Scheme.{0}} (I J : X.IdealSheafData)
    (cover : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ) :
    IsPushout (inclusion (le_sup_left : I ≤ I ⊔ J)).base
      (inclusion (le_sup_right : J ≤ I ⊔ J)).base I.subschemeι.base J.subschemeι.base := by
  refine closedCover_topological_isPushout _ _ _ _ ?_
    I.subschemeι.isClosedEmbedding J.subschemeι.isClosedEmbedding cover ?_
  · exact congrArg (fun m : (I ⊔ J).subscheme ⟶ X => m.base)
      ((inclusion_subschemeι (le_sup_left : I ≤ I ⊔ J)).trans
      (inclusion_subschemeι (le_sup_right : J ≤ I ⊔ J)).symm)
  · intro a b he
    have he' : a.val = b.val := he
    let w : (I ⊔ J).subscheme := ⟨a.val, by
      rw [support_sup]
      exact ⟨a.property, he'.symm ▸ b.property⟩⟩
    refine ⟨w, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact congrArg (fun m : (I ⊔ J).subscheme ⟶ X => m w)
        (inclusion_subschemeι (le_sup_left : I ≤ I ⊔ J))
    · exact (congrArg (fun m : (I ⊔ J).subscheme ⟶ X => m w)
        (inclusion_subschemeι (le_sup_right : J ≤ I ⊔ J))).trans he

end WP.AlgebraicGeometry.MarkedCurves
