import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnramifiedProper
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Relative disjointness is an open condition on the given base,
tested by the actual supports after base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Openness

variable {R K : Type} [CommRing R] [Field K] (p : X ⟶ pt R)
    (I J : X.IdealSheafData)

def separate : Set (pt R) := (p '' ((I.support : Set X) ∩ J.support))ᶜ

theorem isOpen_separate [IsProper p] : IsOpen (separate p I J) :=
  (p.isClosedMap _ (I.support.isClosed.inter J.support.isClosed)).isOpen_compl

theorem separate_iff {z : pt K ⟶ pt R} {i : Y ⟶ X} {q : Y ⟶ pt K}
    (h : IsPullback i q p z) {D E : Y.IdealSheafData}
    (hd : I.comap i = D) (he : J.comap i = E) :
    z (IsLocalRing.closedPoint K) ∈ separate p I J ↔
      Disjoint (D.support : Set Y) (E.support : Set Y) := by
  rw [← hd, ← he, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Set.disjoint_left]
  constructor
  · intro hs y hy ht
    apply hs
    refine ⟨i y,⟨hy,ht⟩,?_⟩
    rw [← Scheme.Hom.comp_apply,h.w,Scheme.Hom.comp_apply]
    exact congrArg z (Subsingleton.elim _ _)
  · rintro hs ⟨x,⟨hx,hx'⟩,hw⟩
    obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := z) x _ hw
    have hy : i (h.isoPullback.inv v) = x := by
      rw [← Scheme.Hom.comp_apply,h.isoPullback_inv_fst]
      exact hv
    apply hs (a := h.isoPullback.inv v)
    · exact show i (h.isoPullback.inv v) ∈ I.support from hy.symm ▸ hx
    · exact show i (h.isoPullback.inv v) ∈ J.support from hy.symm ▸ hx'

end Openness

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
