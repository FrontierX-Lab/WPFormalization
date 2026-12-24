import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.Connected.Clopen

/-! A clopen partition on a genuine flat proper family over a connected
base separates every original field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every nonempty clopen part of the original flat proper family meets
all fibres over a preconnected base. -/
theorem actualClopenFlatProper_image_eq_univ {X S : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [PreconnectedSpace ↥S]
    (U : Set X) (hU : IsClopen U) (hNon : U.Nonempty) : p '' U = Set.univ := by
  have hClosed := p.isClosedMap _ hU.isClosed
  have hOpen := p.isOpenMap _ hU.isOpen
  exact (isClopen_iff.mp ⟨hClosed, hOpen⟩).resolve_left (hNon.image p).ne_empty

/-- A nontrivial clopen part of the original flat proper family separates
all its literal field fibres, with no restriction on the field. -/
theorem actualClopenFlatProper_fieldFibre_not_preconnected {X S : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [PreconnectedSpace ↥S]
    (U : Set X) (hU : IsClopen U) (hNon : U.Nonempty) (hOther : Uᶜ.Nonempty)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    ¬ PreconnectedSpace ↥(pullback y p) := by
  let g := pullback.snd y p
  have hasLift (V : Set X) (hV : IsClopen V) (hne : V.Nonempty) : (g ⁻¹' V).Nonempty := by
    let z := IsLocalRing.closedPoint K
    have hz : y z ∈ p '' V := by
      rw [actualClopenFlatProper_image_eq_univ p V hV hne]
      exact Set.mem_univ _
    obtain ⟨x, hX, hx⟩ := hz
    obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := p) z x hx.symm
    exact ⟨w, by change g w ∈ V; exact hw.symm ▸ hX⟩
  let W := g ⁻¹' U
  have hW : IsClopen W := hU.preimage g.continuous
  have hWne : W.Nonempty := hasLift U hU hNon
  have hWc : Wᶜ.Nonempty := hasLift Uᶜ hU.compl hOther
  intro h
  rcases (preconnectedSpace_iff_clopen.mp h) W hW with he | ht
  · exact hWne.ne_empty he
  · exact hWc.ne_empty (by rw [ht, Set.compl_univ])

end WP.AlgebraicGeometry.MarkedCurves
