import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A finite connected collection of paired directed sides is a tree when
there are exactly two sides per vertex after removing the root contribution. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.BC

variable {V D : Type*} (owner : D → V) (mate : D → D)

/-- Distinct vertices joined by an original pair of directed sides. -/
def pairedSideGraph (hInv : Function.Involutive mate) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ d, owner d = v ∧ owner (mate d) = w
  symm := ⟨by
    rintro v w ⟨hne,d,hv,hw⟩
    exact ⟨hne.symm,mate d,hw,by rwa [hInv]⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

private def pairedSideFirst (e : D ≃ Fin (Nat.card D)) : Set D :=
  {d | e d < e (mate d)}

private def pairedSideFirstEquiv (e : D ≃ Fin (Nat.card D))
    (hInv : Function.Involutive mate) (hFree : ∀ d, mate d ≠ d) :
    pairedSideFirst mate e ≃ ↥((pairedSideFirst mate e)ᶜ) where
  toFun d := ⟨mate d, by
    change ¬e (mate d) < e (mate (mate d))
    rw [hInv]
    exact not_lt_of_gt d.property⟩
  invFun d := ⟨mate d, by
    change e (mate d) < e (mate (mate d))
    rw [hInv]
    have h : ¬e (d : D) < e (mate d) := d.property
    have hne : e (mate d) ≠ e d := fun he => hFree d (e.injective he)
    exact lt_of_le_of_ne (not_lt.mp h) hne⟩
  left_inv d := Subtype.ext (hInv d)
  right_inv d := Subtype.ext (hInv d)

private def pairedSideEdgeMap (hInv : Function.Involutive mate) (e : D ≃ Fin (Nat.card D)) :
    {d : pairedSideFirst mate e // owner d ≠ owner (mate d)} →
      (pairedSideGraph owner mate hInv).edgeSet :=
  fun d => ⟨s(owner d, owner (mate d)), ⟨d.property,d,rfl,rfl⟩⟩

private theorem paired_side_edge_map_surjective (hInv : Function.Involutive mate)
    (hFree : ∀ d, mate d ≠ d) (e : D ≃ Fin (Nat.card D)) :
    Function.Surjective (pairedSideEdgeMap owner mate hInv e) := by
  rintro ⟨p,hp⟩
  induction p using Sym2.ind with
  | _ v w =>
    change v ≠ w ∧ ∃ d, owner d = v ∧ owner (mate d) = w at hp
    obtain ⟨hne,d,hv,hw⟩ := hp
    have hown : owner d ≠ owner (mate d) := by rwa [hv,hw]
    rcases lt_or_gt_of_ne (show e d ≠ e (mate d) from fun h => hFree d (e.injective h).symm)
      with hFirst | hSecond
    · refine ⟨⟨⟨d,hFirst⟩,hown⟩,Subtype.ext ?_⟩
      change s(owner d, owner (mate d)) = s(v,w)
      rw [hv,hw]
    · have hm : mate d ∈ pairedSideFirst mate e := by
        change e (mate d) < e (mate (mate d))
        rwa [hInv]
      have hown' : owner (mate d) ≠ owner (mate (mate d)) := by rw [hInv]; exact hown.symm
      refine ⟨⟨⟨mate d,hm⟩,hown'⟩,Subtype.ext ?_⟩
      change s(owner (mate d), owner (mate (mate d))) = s(v,w)
      rw [hInv,hv,hw,Sym2.eq_swap]

/-- The exact size and connectivity of the original paired sides imply
their graph is a tree, with a unique directed side for each ordered edge. -/
theorem paired_side_graph_tree [Finite V] [Finite D]
    (hInv : Function.Involutive mate) (hFree : ∀ d, mate d ≠ d)
    (hConn : (pairedSideGraph owner mate hInv).Connected)
    (hCount : Nat.card D + 2 = 2 * Nat.card V) :
    (pairedSideGraph owner mate hInv).IsTree ∧
      (∀ d, owner d ≠ owner (mate d)) ∧
      Function.Injective (fun d => (owner d, owner (mate d))) := by
  classical
  let e := Finite.equivFin D
  let F := pairedSideFirst mate e
  let Good := {d : F // owner d ≠ owner (mate d)}
  let G := pairedSideGraph owner mate hInv
  let A : Good → G.edgeSet := pairedSideEdgeMap owner mate hInv e
  have hHalf : Nat.card D = 2 * Nat.card F := by
    have hSplit := Nat.card_congr (Equiv.Set.sumCompl F)
    rw [Nat.card_sum, ←Nat.card_congr (pairedSideFirstEquiv mate e hInv hFree)] at hSplit
    calc
      Nat.card D = Nat.card F + Nat.card F := hSplit.symm
      _ = 2 * Nat.card F := (two_mul _).symm
  have hLower := hConn.card_vert_le_card_edgeSet_add_one
  have hEdge := Nat.card_le_card_of_surjective A
    (paired_side_edge_map_surjective owner mate hInv hFree e)
  have hGood := Nat.card_le_card_of_injective (Subtype.val : Good → F) Subtype.val_injective
  change Nat.card V ≤ Nat.card G.edgeSet + 1 at hLower
  change Nat.card G.edgeSet ≤ Nat.card Good at hEdge
  change Nat.card Good ≤ Nat.card F at hGood
  have hExact : Nat.card G.edgeSet + 1 = Nat.card V := by
    omega
  have hCards : Nat.card Good = Nat.card F := by
    omega
  have hAll : Function.Bijective (Subtype.val : Good → F) :=
    Function.Injective.bijective_of_nat_card_le Subtype.val_injective hCards.ge
  have hA : Function.Injective A := by
    apply ((Nat.bijective_iff_surjective_and_card A).mpr
      ⟨paired_side_edge_map_surjective owner mate hInv hFree e,?_⟩).1
    omega
  have hNoLoop (d : D) : owner d ≠ owner (mate d) := by
    rcases lt_or_gt_of_ne (show e d ≠ e (mate d) from fun h => hFree d (e.injective h).symm)
      with h | h
    · obtain ⟨q,hq⟩ := hAll.2 ⟨d,h⟩
      have he := congrArg (Subtype.val : F → D) hq
      simpa only [he] using q.property
    · have hd : mate d ∈ F := by
        change e (mate d) < e (mate (mate d))
        rwa [hInv]
      obtain ⟨q,hq⟩ := hAll.2 ⟨mate d,hd⟩
      have he := congrArg (Subtype.val : F → D) hq
      have hq' : owner (mate d) ≠ owner (mate (mate d)) := by simpa only [he] using q.property
      rw [hInv] at hq'
      exact hq'.symm
  have hFirst (d d' : D) (hd : d ∈ F) (hd' : d' ∈ F)
      (h : s(owner d, owner (mate d)) = s(owner d', owner (mate d'))) : d = d' := by
    have hEq := hA (a₁ := ⟨⟨d,hd⟩,hNoLoop d⟩) (a₂ := ⟨⟨d',hd'⟩,hNoLoop d'⟩) (Subtype.ext h)
    exact congrArg (fun q : Good => (q.val.val : D)) hEq
  have hLater (d : D) (h : d ∉ F) : mate d ∈ F := by
    change e (mate d) < e (mate (mate d))
    rw [hInv]
    exact lt_of_le_of_ne (not_lt.mp h) (fun he => hFree d (e.injective he))
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hConn,hExact⟩,hNoLoop,?_⟩
  intro d d' hd
  have hl := congrArg Prod.fst hd
  have hr := congrArg Prod.snd hd
  change owner d = owner d' at hl
  change owner (mate d) = owner (mate d') at hr
  by_cases hdF : d ∈ F <;> by_cases hdF' : d' ∈ F
  · exact hFirst d d' hdF hdF' (by rw [hl,hr])
  · have hm := hFirst d (mate d') hdF (hLater d' hdF') (by rw [hInv,hl,hr,Sym2.eq_swap])
    exact (hNoLoop d' (hl.symm.trans (congrArg owner hm))).elim
  · have hm := hFirst (mate d) d' (hLater d hdF) hdF' (by rw [hInv,hl,hr,Sym2.eq_swap])
    exact (hNoLoop d (hl.trans (congrArg owner hm).symm)).elim
  · exact hInv.injective (hFirst (mate d) (mate d') (hLater d hdF) (hLater d' hdF')
      (by rw [hInv d,hInv d',hl,hr]))

end WP.V5.Brownian.BC
