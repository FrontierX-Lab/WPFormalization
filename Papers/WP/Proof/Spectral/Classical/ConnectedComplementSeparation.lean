import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected

/-! Separation of three marked points by disjoint connected sets. -/

noncomputable section

open Set Topology

namespace WP.V5.Spectral.Classical

private theorem closure_componentIn_inter_subset
    {X : Type*} [TopologicalSpace X] {U : Set X} {x : X} (hx : x ∈ U) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  rw [connectedComponentIn_eq_image hx]
  intro p hp
  let q : U := ⟨p, hp.2⟩
  have hq : q ∈ closure (connectedComponent (⟨x,hx⟩ : U)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hp.1
  have hClosed : IsClosed (connectedComponent (⟨x,hx⟩ : U)) := isClosed_connectedComponent
  exact ⟨q, hClosed.closure_eq ▸ hq, rfl⟩

/-- For a nonempty connected closed set in a locally connected connected space,
the complement of each component of its complement is connected. -/
theorem connected_complement_of_complement_component
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKC : IsConnected K) (x : X) (hx : x ∉ K) :
    IsConnected (connectedComponentIn Kᶜ x)ᶜ := by
  classical
  let C (y : X) := connectedComponentIn Kᶜ y
  let O := C x
  have hOut (y : X) : C y ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hInter (y : X) (hy : y ∉ K) : (closure (C y) ∩ K).Nonempty := by
    by_contra hNo
    have hIn : closure (C y) ⊆ C y := by
      intro p hp
      have hpK : p ∉ K := fun h => hNo ⟨p,hp,h⟩
      exact closure_componentIn_inter_subset hy ⟨hp,hpK⟩
    have hClosed : IsClosed (C y) := le_antisymm hIn subset_closure ▸ isClosed_closure
    have hOpen : IsOpen (C y) := hK.isOpen_compl.connectedComponentIn
    have hFull : C y = univ := (show IsClopen (C y) from ⟨hClosed,hOpen⟩).eq_univ
      ⟨y,mem_connectedComponentIn hy⟩
    obtain ⟨k,hk⟩ := hKC.nonempty
    have hk' : k ∈ C y := hFull.symm ▸ mem_univ k
    exact hOut y hk' hk
  have hAll (y : X) (hy : y ∉ K) : IsConnected (K ∪ closure (C y)) := by
    have hc : IsConnected (closure (C y)) := (isConnected_connectedComponentIn_iff.mpr hy).closure
    have hTouch : (K ∩ closure (C y)).Nonempty := by rw [inter_comm]; exact hInter y hy
    exact IsConnected.union hTouch hKC hc
  let P : Set (Set X) := {S | S = K ∨ ∃ y : X, y ∉ K ∧ y ∉ O ∧ S = K ∪ closure (C y)}
  have hEq : ⋃₀ P = Oᶜ := by
    ext p
    constructor
    · rintro ⟨S,(rfl | ⟨y,hy,hyO,rfl⟩),hp⟩ hpO
      · exact hOut x hpO hp
      · rcases hp with hp | hp
        · exact hOut x hpO hp
        · have hpC := closure_componentIn_inter_subset hy ⟨hp,hOut x hpO⟩
          have hxy : O = C y := (connectedComponentIn_eq hpO).trans (connectedComponentIn_eq hpC).symm
          exact hyO (hxy.symm ▸ mem_connectedComponentIn hy)
    · intro hp
      by_cases hpK : p ∈ K
      · exact ⟨K,Or.inl rfl,hpK⟩
      · exact ⟨K ∪ closure (C p),Or.inr ⟨p,hpK,hp,rfl⟩,
          Or.inr (subset_closure (mem_connectedComponentIn hpK))⟩
  have hSets : ∀ S ∈ P, IsConnected S := by
    rintro _ (rfl | ⟨y,hy,_,rfl⟩)
    · exact hKC
    · exact hAll y hy
  obtain ⟨k,hk⟩ := hKC.nonempty
  have hkAll : ∀ S ∈ P, k ∈ S := by
    rintro _ (rfl | ⟨y,_,_,rfl⟩)
    · exact hk
    · exact Or.inl hk
  rw [← hEq]
  exact ⟨⟨k,⟨K,Or.inl rfl,hk⟩⟩, isPreconnected_sUnion k P hkAll
    (fun S hS => (hSets S hS).isPreconnected)⟩

/-- For two disjoint connected sets, one of which is closed, one complement
has a connected component containing two of the three marked points. -/
theorem disjoint_connected_sets_cannot_both_separate_three_marks
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {K L : Set X} (hK : IsClosed K) (hKC : IsConnected K)
    (hLC : IsConnected L) (hDisj : Disjoint K L) (p : Fin 3 → X) :
    ∃ i j : Fin 3, i ≠ j ∧
      (p j ∈ connectedComponentIn Kᶜ (p i) ∨ p j ∈ connectedComponentIn Lᶜ (p i)) := by
  classical
  by_contra hNo
  obtain ⟨x,hxL⟩ := hLC.nonempty
  have hLsub : L ⊆ Kᶜ := fun y hyL hyK => Set.disjoint_left.mp hDisj hyK hyL
  let O := connectedComponentIn Kᶜ x
  have hLO : L ⊆ O := hLC.isPreconnected.subset_connectedComponentIn hxL hLsub
  have hSep {i j : Fin 3} (hne : i ≠ j) (hi : p i ∈ O) (hj : p j ∈ O) : False := by
    have he : O = connectedComponentIn Kᶜ (p i) := connectedComponentIn_eq hi
    exact hNo ⟨i,j,hne,Or.inl (he ▸ hj)⟩
  have hTwo : ∃ i j : Fin 3, i ≠ j ∧ p i ∉ O ∧ p j ∉ O := by
    by_cases h0 : p 0 ∈ O
    · exact ⟨1,2,by decide, hSep (by decide : (0 : Fin 3) ≠ 1) h0,
        hSep (by decide : (0 : Fin 3) ≠ 2) h0⟩
    by_cases h1 : p 1 ∈ O
    · exact ⟨0,2,by decide,h0,hSep (by decide : (1 : Fin 3) ≠ 2) h1⟩
    exact ⟨0,1,by decide,h0,h1⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hTwo
  have hOC : IsConnected Oᶜ := connected_complement_of_complement_component hK hKC x (hLsub hxL)
  have hSub : Oᶜ ⊆ Lᶜ := compl_subset_compl.mpr hLO
  have hPair := hOC.isPreconnected.subset_connectedComponentIn (show p i ∈ Oᶜ from hi) hSub hj
  exact hNo ⟨i,j,hij,Or.inr hPair⟩

end WP.V5.Spectral.Classical
