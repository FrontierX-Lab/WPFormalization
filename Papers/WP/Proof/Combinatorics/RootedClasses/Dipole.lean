import Papers.WP.Proof.Combinatorics.AnchoredLeading.Rigidity
import Papers.WP.Proof.Combinatorics.RootedGenus.Data

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.AnchoredLeading WP.V5.Stage1.CarrierCut

/-- A nontrivial automorphism of connected incidence which preserves every
individual original edge up to endpoint flip has no fixed vertex. -/
theorem edgewise_nontrivial_no_fixed {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (v : Equiv.Perm (Fin D.components))
    (b : Fin r → Bool)
    (hedge : ∀ e j, v (D.edgeVertex (e,j))=D.edgeVertex (e,if b e then j.rev else j))
    (hnon : ∃ c, v c≠c) : ∀ c, v c≠c := by
  intro c hfix
  obtain ⟨a,ha⟩ := hnon
  exact ha (edgewise_vertex_fixed D hc v b hedge c hfix a)

/-- Under the same nontrivial edgewise action, each adjacent pair is swapped.
This is a conclusion from original endpoint identities, with no simplicity,
no-loop or eigenvalue assumption. -/
theorem edgewise_adjacent_swap {n r : ℕ} (D : MulticurveCutData n r)
    (v : Equiv.Perm (Fin D.components)) (b : Fin r → Bool)
    (hedge : ∀ e j, v (D.edgeVertex (e,j))=D.edgeVertex (e,if b e then j.rev else j))
    (hnofix : ∀ c, v c≠c) {a c : Fin D.components}
    (hadj : D.AdjacentWithin Finset.univ a c) : v a=c ∧ v c=a := by
  obtain ⟨_,_,e,⟨h0,h1⟩|⟨h1,h0⟩⟩ := hadj
  · have he0 := hedge e 0
    have he1 := hedge e 1
    cases hbe : b e
    · have hf : v a=a := by simpa [hbe,h0] using he0
      exact (hnofix a hf).elim
    · constructor
      · simpa [hbe,h0,h1] using he0
      · simpa [hbe,h0,h1] using he1
  · have he0 := hedge e 0
    have he1 := hedge e 1
    cases hbe : b e
    · have hf : v a=a := by simpa [hbe,h1] using he1
      exact (hnofix a hf).elim
    · constructor
      · simpa [hbe,h0,h1] using he1
      · simpa [hbe,h0,h1] using he0

/-- A connected original edge-labelled graph with a nontrivial edgewise
vertex action has exactly two vertices, allowing parallel edges. -/
theorem edgewise_nontrivial_components_two {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (v : Equiv.Perm (Fin D.components))
    (b : Fin r → Bool)
    (hedge : ∀ e j, v (D.edgeVertex (e,j))=D.edgeVertex (e,if b e then j.rev else j))
    (hnon : ∃ c, v c≠c) : D.components=2 := by
  have hnofix := edgewise_nontrivial_no_fixed D hc v b hedge hnon
  obtain ⟨root,hr⟩ := hnon
  have hlow : 2 ≤ D.components := by
    have hcard : 1 < (Finset.univ : Finset (Fin D.components)).card :=
      Finset.one_lt_card.mpr ⟨root,Finset.mem_univ _,v root,Finset.mem_univ _,Ne.symm hr⟩
    simp only [Finset.card_univ,Fintype.card_fin] at hcard
    omega
  have hrpos : 1 ≤ r := by
    have hbound := connected_components_le D hc
    omega
  have hinvol : v (v root)=root := by
    obtain ⟨⟨e,j⟩,he⟩ := CutGraphData.edgeVertex_surjective D hrpos hc root
    cases hbe : b e
    · have hf : v root=root := by
        have hj := hedge e j
        simpa [hbe,he] using hj
      exact (hnofix root hf).elim
    · have hj : v (D.edgeVertex (e,j))=D.edgeVertex (e,j.rev) := by simpa [hbe] using hedge e j
      have hjr : v (D.edgeVertex (e,j.rev))=D.edgeVertex (e,j) := by simpa [hbe] using hedge e j.rev
      rw [←he]
      exact (congrArg v hj).trans hjr
  have hpair (c : Fin D.components) : c=root ∨ c=v root := by
    have hp := hc.2 root (Finset.mem_univ _) c (Finset.mem_univ _)
    induction hp with
    | refl => exact Or.inl rfl
    | @tail a c hp hadj ih =>
      have hs := edgewise_adjacent_swap D v b hedge hnofix hadj
      rcases ih with ha|ha
      · exact Or.inr (hs.1.symm.trans (congrArg v ha))
      · exact Or.inl (hs.1.symm.trans ((congrArg v ha).trans hinvol))
  have hsub : (Finset.univ : Finset (Fin D.components)) ⊆ {root,v root} := by
    intro c _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hpair c
  have hupper := Finset.card_le_card hsub
  have hpaircard : ({root,v root} : Finset (Fin D.components)).card ≤ 2 :=
    Finset.card_insert_le _ _ |>.trans (by simp)
  simp only [Finset.card_univ,Fintype.card_fin] at hupper
  omega

end WP.V5.Stage1.RootedClasses
