import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen

/-! A connected regular region occupies one side of a connected locally
flat frontier component. The statement keeps the actual ambient open
sides and their literal common frontier for relative exterior arguments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
universe u

namespace WP.V5.Stage1.SupportRelativeCandidate

variable {X : Type u} [TopologicalSpace X]

private def regionSideNeighborhoods (W A B : Set X) : Set X :=
  ⋃ V : {V : Set X // IsOpen V ∧ V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W}, V.val

private theorem isOpen_regionSideNeighborhoods (W A B : Set X) :
    IsOpen (regionSideNeighborhoods W A B) := isOpen_iUnion fun V => V.property.1

private theorem regionSideNeighborhoods_hits {W A B : Set X} {p : X} (h : p ∈ regionSideNeighborhoods W A B) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W := by
  obtain ⟨V,hV⟩ := mem_iUnion.mp h
  exact ⟨V.val,V.property.1,hV,V.property.2.1,V.property.2.2⟩

private theorem disjoint_other_side_on_region (W A B : Set X) :
    Disjoint (regionSideNeighborhoods W A B ∩ B) W := by
  apply disjoint_left.mpr
  intro x hx hW
  obtain ⟨V,_,hxV,_,hDisj⟩ := regionSideNeighborhoods_hits hx.1
  exact disjoint_left.mp hDisj ⟨hxV,hx.2⟩ hW

private theorem region_disjoint_opposite_side {W L A B : Set X}
    (hW : IsPreconnected W) (hL : L.Nonempty) (hLW : L ⊆ W)
    (hLA : L ⊆ regionSideNeighborhoods W A B)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hCover : W ⊆ (A ∪ L) ∪ B) : Disjoint B W := by
  let O := A ∪ regionSideNeighborhoods W A B
  have hO : IsOpen O := hA.union (isOpen_regionSideNeighborhoods W A B)
  have hCov : W ⊆ O ∪ B := by
    intro x hx
    rcases hCover hx with (hA | hL) | hB
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr (hLA hL))
    · exact Or.inr hB
  have hHit : (W ∩ O).Nonempty := by
    obtain ⟨p,hp⟩ := hL
    exact ⟨p,hLW hp,Or.inr (hLA hp)⟩
  apply disjoint_left.mpr
  intro p hpB hpW
  obtain ⟨x,hxW,hxO,hxB⟩ := hW O B hO hB hCov hHit ⟨p,hpW,hpB⟩
  rcases hxO with hxA | hxS
  · exact disjoint_left.mp hAB hxA hxB
  · exact disjoint_left.mp (disjoint_other_side_on_region W A B) ⟨hxS,hxB⟩ hxW

/-- A connected ambient region cannot lie on both sides of one of its
connected frontier components if every local collar has exactly one
interior side. In the exterior argument each side is the actual Jordan
side, and local one-sidedness is proved from regular closedness below. -/
theorem connected_region_occupies_one_side {W L A B : Set X}
    (hW : IsPreconnected W) (hL : IsConnected L) (hLW : L ⊆ W)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hClA : L ⊆ closure A)
    (hCover : W ⊆ (A ∪ L) ∪ B)
    (hLocal : ∀ p ∈ L, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ((V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W) ∨
        (V ∩ B ⊆ W ∧ Disjoint (V ∩ A) W))) :
    Disjoint A W ∨ Disjoint B W := by
  let OA := regionSideNeighborhoods W A B
  let OB := regionSideNeighborhoods W B A
  have hCov : L ⊆ OA ∪ OB := by
    intro p hp
    obtain ⟨V,hV,hpV,hLoc⟩ := hLocal p hp
    exact hLoc.imp (fun ⟨hi,ho⟩ => mem_iUnion.mpr ⟨⟨V,hV,hi,ho⟩,hpV⟩)
      (fun ⟨hi,ho⟩ => mem_iUnion.mpr ⟨⟨V,hV,hi,ho⟩,hpV⟩)
  have hNoMixed (p : X) (hp : p ∈ L) (hpA : p ∈ OA) (hpB : p ∈ OB) : False := by
    obtain ⟨V,hV,hpV,hVA,_⟩ := regionSideNeighborhoods_hits hpA
    obtain ⟨Z,hZ,hpZ,_,hZA⟩ := regionSideNeighborhoods_hits hpB
    obtain ⟨x,hxVZ,hxA⟩ := mem_closure_iff.mp (hClA hp) (V ∩ Z) (hV.inter hZ) ⟨hpV,hpZ⟩
    exact disjoint_left.mp hZA ⟨hxVZ.2,hxA⟩ (hVA ⟨hxVZ.1,hxA⟩)
  have hChoice : L ⊆ OA ∨ L ⊆ OB := by
    by_cases hLA : L ⊆ OA
    · exact Or.inl hLA
    · right
      obtain ⟨p,hp,hpA⟩ := not_subset.mp hLA
      have hpB := (hCov hp).resolve_left hpA
      intro x hx
      refine (hCov hx).resolve_left fun hxA => ?_
      obtain ⟨y,hy,hyA,hyB⟩ := hL.isPreconnected OA OB
        (isOpen_regionSideNeighborhoods W A B) (isOpen_regionSideNeighborhoods W B A)
        hCov ⟨x,hx,hxA⟩ ⟨p,hp,hpB⟩
      exact hNoMixed y hy hyA hyB
  rcases hChoice with hLA | hLB
  · exact Or.inr (region_disjoint_opposite_side hW hL.nonempty hLW hLA hA hB hAB hCover)
  · have hCov' : W ⊆ (B ∪ L) ∪ A := by
      intro x hx
      rcases hCover hx with (hA | hL) | hB
      · exact Or.inr hA
      · exact Or.inl (Or.inr hL)
      · exact Or.inl (Or.inl hB)
    exact Or.inl (region_disjoint_opposite_side hW hL.nonempty hLW hLB hB hA hAB.symm hCov')

/-- Local flattening of a boundary component gives enough information for
its one-sidedness. Interior density rules out omitting both open sides,
and the actual frontier rules out containing both. -/
theorem regular_region_local_one_side {W L A B V : Set X} {p : X}
    (hReg : closure (interior W) = W) (hL : L ⊆ frontier W)
    (hPart : A ∪ B = Lᶜ) (hV : IsOpen V) (hpV : p ∈ V) (hpL : p ∈ L)
    (hFront : V ∩ frontier W ⊆ L)
    (hConnA : IsPreconnected (V ∩ A)) (hConnB : IsPreconnected (V ∩ B)) :
    (V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W) ∨
      (V ∩ B ⊆ W ∧ Disjoint (V ∩ A) W) := by
  have hW : IsClosed W := hReg ▸ isClosed_closure
  have hLW : L ⊆ W := fun _ hp => hW.closure_eq ▸ (hL hp).1
  have hDis : Disjoint (interior W) Wᶜ := disjoint_left.mpr fun _ h hc => hc (interior_subset h)
  have hCase {S : Set X} (hS : S ⊆ A ∪ B) (hSV : S ⊆ V) (hConn : IsPreconnected S) :
      S ⊆ W ∨ Disjoint S W := by
    have hCov : S ⊆ interior W ∪ Wᶜ := by
      intro x hx
      by_cases hxW : x ∈ W
      · left
        by_contra hn
        have hf : x ∈ frontier W := ⟨subset_closure hxW,hn⟩
        have hNotL : x ∉ L := by
          change x ∈ Lᶜ
          rw [← hPart]
          exact hS hx
        exact hNotL (hFront ⟨hSV hx,hf⟩)
      · exact Or.inr hxW
    exact (hConn.subset_or_subset isOpen_interior hW.isOpen_compl hDis hCov).imp
      (fun hS => hS.trans interior_subset) (fun hS => disjoint_left.mpr fun _ hx => hS hx)
  have hCaseA := hCase (show V ∩ A ⊆ A ∪ B from inter_subset_right.trans subset_union_left)
    inter_subset_left hConnA
  have hCaseB := hCase (show V ∩ B ⊆ A ∪ B from inter_subset_right.trans subset_union_right)
    inter_subset_left hConnB
  rcases hCaseA with hIA | hOA <;> rcases hCaseB with hIB | hOB
  · exfalso
    have hSub : V ⊆ W := by
      intro y hy
      by_cases hyL : y ∈ L
      · exact hLW hyL
      · have hy' : y ∈ A ∪ B := hPart.symm ▸ hyL
        exact hy'.elim (fun h => hIA ⟨hy,h⟩) (fun h => hIB ⟨hy,h⟩)
    exact (hL hpL).2 (interior_maximal hSub hV hpV)
  · exact Or.inl ⟨hIA,hOB⟩
  · exact Or.inr ⟨hIB,hOA⟩
  · exfalso
    have hpCl : p ∈ closure (interior W) := hReg.symm ▸ hLW hpL
    obtain ⟨y,hyV,hyI⟩ := mem_closure_iff.mp hpCl V hV hpV
    have hyL : y ∉ L := fun hy => (hL hy).2 hyI
    have hyAB : y ∈ A ∪ B := hPart.symm ▸ hyL
    exact hyAB.elim (fun h => disjoint_left.mp hOA ⟨hyV,h⟩ (interior_subset hyI))
      (fun h => disjoint_left.mp hOB ⟨hyV,h⟩ (interior_subset hyI))

/-- The entire unoccupied Jordan side is one actual complement component,
with the literal common frontier. -/
theorem connectedComponentIn_compl_eq_unoccupied_side {W L A B : Set X} {p : X}
    (hLW : L ⊆ W) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hPart : A ∪ B = Lᶜ) (hBConn : IsPreconnected B) (hp : p ∈ B)
    (hFree : Disjoint B W) (hClosure : closure B = B ∪ L) :
    connectedComponentIn Wᶜ p = B ∧ closure (connectedComponentIn Wᶜ p) \
      connectedComponentIn Wᶜ p = L := by
  have hBSub : B ⊆ Wᶜ := fun _ hx => disjoint_left.mp hFree hx
  have hpW : p ∈ Wᶜ := hBSub hp
  have hCov : connectedComponentIn Wᶜ p ⊆ A ∪ B := by
    rw [hPart]
    exact (connectedComponentIn_subset Wᶜ p).trans (compl_subset_compl.mpr hLW)
  have hChoice := isPreconnected_connectedComponentIn.subset_or_subset hA hB hAB hCov
  have hEq : connectedComponentIn Wᶜ p = B := by
    apply le_antisymm _ (hBConn.subset_connectedComponentIn hp hBSub)
    exact hChoice.resolve_left fun h => disjoint_left.mp hAB (h (mem_connectedComponentIn hpW)) hp
  refine ⟨hEq,?_⟩
  rw [hEq,hClosure,union_sdiff_left]
  have hLB : Disjoint L B := disjoint_left.mpr fun y hyL hyB =>
    (show y ∈ Lᶜ from hPart ▸ (Or.inr hyB : y ∈ A ∪ B)) hyL
  ext x
  exact ⟨fun h => h.1,fun hx => ⟨hx,disjoint_left.mp hLB hx⟩⟩

end WP.V5.Stage1.SupportRelativeCandidate
