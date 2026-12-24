import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Closure

/-! In a chart split by a contour, regular openness forces the cut to
occupy exactly one geometric side. -/

set_option autoImplicit false
open Set

namespace WP.Spectral.RelativeGeodesic

/-- The local frontier of a regular open cut has an unambiguous side.
A separating chart consists of two preconnected open pieces and their
common dividing arc, which both pieces approach. -/
theorem regular_open_cut_selects_one_local_side
    {X : Type*} [TopologicalSpace X] {D R U L F : Set X}
    (hD : IsOpen D) (hRegular : interior (closure D) = D) (hR : IsOpen R)
    (hPart : R = (U ∪ L) ∪ F) (hU : IsPreconnected U) (hL : IsPreconnected L)
    (hUF : Disjoint U F) (hLF : Disjoint L F)
    (hFrontier : R ∩ frontier D = F) (hF : F.Nonempty)
    (hApproach : F ⊆ closure U) :
    (D ∩ R = U ∧ Disjoint D L) ∨ (D ∩ R = L ∧ Disjoint D U) := by
  have hUin : U ⊆ R := (subset_union_left.trans subset_union_left).trans hPart.ge
  have hLin : L ⊆ R := (subset_union_right.trans subset_union_left).trans hPart.ge
  have hFin : F ⊆ R := subset_union_right.trans hPart.ge
  have hfEq : frontier D = closure D \ D := by rw [frontier,hD.interior_eq]
  have hNF : Disjoint D F := by
    rw [← hFrontier,hfEq]
    exact disjoint_left.mpr (fun _ hx hy => hy.2.2 hx)
  have chooseSide {W : Set X} (hWR : W ⊆ R) (hWF : Disjoint W F) (hW : IsPreconnected W) :
      W ⊆ D ∨ W ⊆ (closure D)ᶜ := by
    refine hW.subset_or_subset hD isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.mpr subset_closure) ?_
    intro x hx
    by_cases h : x ∈ D
    · exact Or.inl h
    · exact Or.inr fun hc => Set.disjoint_left.mp hWF hx (hFrontier ▸ ⟨hWR hx,hfEq.symm ▸ ⟨hc,h⟩⟩)
  have hChoose {W₁ W₂ : Set X} (hW₁ : W₁ ⊆ D) (hW₁R : W₁ ⊆ R)
      (hW₂ : W₂ ⊆ (closure D)ᶜ) (hp : R = (W₁ ∪ W₂) ∪ F) :
      D ∩ R = W₁ ∧ Disjoint D W₂ := by
    have hDis : Disjoint D W₂ := Set.disjoint_left.mpr (fun _ hd hw => hW₂ hw (subset_closure hd))
    refine ⟨subset_antisymm ?_ (fun x hx => ⟨hW₁ hx,hW₁R hx⟩),hDis⟩
    rintro x ⟨hxD,hxR⟩
    rcases hp ▸ hxR with (hx | hx) | hx
    · exact hx
    · exact (Set.disjoint_left.mp hDis hxD hx).elim
    · exact (Set.disjoint_left.mp hNF hxD hx).elim
  rcases chooseSide hUin hUF hU with hUD | hUN
  · rcases chooseSide hLin hLF hL with hLD | hLN
    · obtain ⟨x,hx⟩ := hF
      have hc : R ⊆ closure D := by
        rw [hPart]
        exact union_subset (union_subset (hUD.trans subset_closure) (hLD.trans subset_closure))
          (hApproach.trans (closure_mono hUD))
      have hRD : R ⊆ D := hRegular ▸ hR.subset_interior_iff.mpr hc
      exact (Set.disjoint_left.mp hNF (hRD (hFin hx)) hx).elim
    · exact Or.inl (hChoose hUD hUin hLN hPart)
  · rcases chooseSide hLin hLF hL with hLD | hLN
    · exact Or.inr (hChoose hLD hLin hUN (by rw [hPart,union_comm U L]))
    · obtain ⟨x,hx⟩ := hF
      have hxR := hFin hx
      have hxClosure : x ∈ closure D := (hfEq ▸ ((hFrontier.symm ▸ hx : x ∈ R ∩ frontier D).2)).1
      obtain ⟨y,hyR,hyD⟩ := mem_closure_iff.mp hxClosure R hR hxR
      rcases hPart ▸ hyR with (hy | hy) | hy
      · exact (hUN hy (subset_closure hyD)).elim
      · exact (hLN hy (subset_closure hyD)).elim
      · exact (Set.disjoint_left.mp hNF hyD hy).elim

end WP.Spectral.RelativeGeodesic
