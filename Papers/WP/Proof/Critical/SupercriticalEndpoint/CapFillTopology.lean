import Mathlib.Topology.Connected.Basic

/-! Filling a two-sided cut by closed caps in the complement of its cut curves. -/

set_option autoImplicit false

namespace WP.V5.CommonBoundary

open Set

variable {α ι : Type*}

/-- Fill a side with every cap meeting it. -/
def filledSide (side : Set α) (cap : ι → Set α) : Set α :=
  side ∪ ⋃ i : {i // (side ∩ cap i).Nonempty}, cap i

lemma subset_filledSide (side : Set α) (cap : ι → Set α) :
    side ⊆ filledSide side cap := subset_union_left

variable [TopologicalSpace α]

private lemma isConnected_filledSide {side : Set α} (hs : IsConnected side)
    {cap : ι → Set α} (hc : ∀ i, IsPreconnected (cap i)) :
    IsConnected (filledSide side cap) := by
  obtain ⟨p, hp⟩ := hs.nonempty
  have hside := hs.isPreconnected.subset_connectedComponentIn hp (subset_filledSide side cap)
  have hcover : filledSide side cap ⊆ connectedComponentIn (filledSide side cap) p := by
    intro x hx
    rcases hx with hx | hx
    · exact hside hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hcap : cap i ⊆ filledSide side cap := fun _ hy =>
        Or.inr (mem_iUnion_of_mem i hy)
      exact ((hs.isPreconnected.union' i.property (hc i)).subset_connectedComponentIn
        (mem_union_left _ hp) (union_subset (subset_filledSide side cap) hcap))
        (mem_union_right _ hi)
  have heq := hcover.antisymm (connectedComponentIn_subset _ _)
  rw [heq, isConnected_connectedComponentIn_iff]
  exact subset_filledSide side cap hp

/-- A connected attachment meets exactly one of the root's closed sides.
The filled sides partition the cut complement into connected components. -/
theorem filledSide_components [Finite ι] {left right : Set α} {cap : ι → Set α}
    (hl : IsConnected left) (hr : IsConnected right)
    (hlc : IsClosed left) (hrc : IsClosed right) (hd : Disjoint left right)
    (hc : ∀ i, IsConnected (cap i)) (hcc : ∀ i, IsClosed (cap i))
    (hcd : Pairwise fun i j => Disjoint (cap i) (cap j))
    (hattach : ∀ i, IsConnected (cap i ∩ (left ∪ right)))
    (hcover : left ∪ right ∪ (⋃ i, cap i) = univ) :
    (∀ i, Xor (left ∩ cap i).Nonempty (right ∩ cap i).Nonempty) ∧
      ∃ p q : α, connectedComponent p = filledSide left cap ∧
        connectedComponent q = filledSide right cap ∧
        Disjoint (connectedComponent p) (connectedComponent q) ∧
        connectedComponent p ∪ connectedComponent q = univ := by
  classical
  have hattachOne (i : ι) : Xor (left ∩ cap i).Nonempty (right ∩ cap i).Nonempty := by
    have hnot (hL : (left ∩ cap i).Nonempty) (hR : (right ∩ cap i).Nonempty) : False := by
      obtain ⟨x, hxL, hxc⟩ := hL
      obtain ⟨y, hyR, hyc⟩ := hR
      obtain ⟨z, _, hzL, hzR⟩ := isPreconnected_closed_iff.mp (hattach i).isPreconnected
        left right hlc hrc inter_subset_right ⟨x, ⟨hxc, Or.inl hxL⟩, hxL⟩
        ⟨y, ⟨hyc, Or.inr hyR⟩, hyR⟩
      exact disjoint_left.mp hd hzL hzR
    obtain ⟨x, hxc, hxL | hxR⟩ := (hattach i).nonempty
    · have hL : (left ∩ cap i).Nonempty := ⟨x, hxL, hxc⟩
      exact Or.inl ⟨hL, hnot hL⟩
    · have hR : (right ∩ cap i).Nonempty := ⟨x, hxR, hxc⟩
      exact Or.inr ⟨hR, fun hL => hnot hL hR⟩
  have hdis : Disjoint (filledSide left cap) (filledSide right cap) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact disjoint_left.mp hd hx hy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact (hattachOne i).elim (fun h => h.2 i.property) (fun h => h.2 ⟨x, hx, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (hattachOne i).elim (fun h => h.2 ⟨x, hy, hi⟩) (fun h => h.2 i.property)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      by_cases hij : i.val = j.val
      · have hj' : (right ∩ cap i).Nonempty := hij ▸ j.property
        exact (hattachOne i).elim (fun h => h.2 hj') (fun h => h.2 i.property)
      · exact disjoint_left.mp (hcd hij) hi hj
  have hunion : filledSide left cap ∪ filledSide right cap = univ := by
    apply eq_univ_of_univ_subset
    intro x hx
    rw [← hcover] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (subset_filledSide _ _ hx)
    · exact Or.inr (subset_filledSide _ _ hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases hattachOne i with h | h
      · exact Or.inl (Or.inr (mem_iUnion_of_mem ⟨i, h.1⟩ hi))
      · exact Or.inr (Or.inr (mem_iUnion_of_mem ⟨i, h.1⟩ hi))
  have hclosed {s : Set α} (hs : IsClosed s) : IsClosed (filledSide s cap) :=
    hs.union (isClosed_iUnion_of_finite fun i => hcc i)
  have hcomponent {s t : Set α} (hs : IsConnected s) (hso : IsOpen s) (hto : IsOpen t)
      (hst : Disjoint s t) (hU : s ∪ t = univ) (x : α) (hx : x ∈ s) :
      connectedComponent x = s := by
    rcases isPreconnected_connectedComponent.subset_or_subset hso hto hst
        (by rw [hU]; exact subset_univ _) with h | h
    · exact h.antisymm (hs.isPreconnected.subset_connectedComponent hx)
    · exact (disjoint_left.mp hst hx (h mem_connectedComponent)).elim
  have hcompl : (filledSide left cap)ᶜ = filledSide right cap := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ filledSide left cap ∪ filledSide right cap := by rw [hunion]; trivial
      exact hx'.resolve_left hx
    · exact fun hx hy => disjoint_left.mp hdis hy hx
  have hlo : IsOpen (filledSide left cap) := by
    rw [← compl_compl (filledSide left cap), hcompl]
    exact (hclosed hrc).isOpen_compl
  have hro : IsOpen (filledSide right cap) := hcompl ▸ (hclosed hlc).isOpen_compl
  obtain ⟨p, hp⟩ := hl.nonempty
  obtain ⟨q, hq⟩ := hr.nonempty
  have hp' := hcomponent (isConnected_filledSide hl fun i => (hc i).isPreconnected)
    hlo hro hdis hunion p (subset_filledSide _ _ hp)
  have hq' := hcomponent (isConnected_filledSide hr fun i => (hc i).isPreconnected)
    hro hlo hdis.symm ((union_comm _ _).trans hunion) q (subset_filledSide _ _ hq)
  exact ⟨hattachOne, p, q, hp', hq', hp' ▸ hq' ▸ hdis, hp' ▸ hq' ▸ hunion⟩

end WP.V5.CommonBoundary
