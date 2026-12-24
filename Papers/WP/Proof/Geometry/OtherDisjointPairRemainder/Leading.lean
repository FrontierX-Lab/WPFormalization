import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Profile
import Papers.WP.Proof.Combinatorics.TreeSides.Planar
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeStar

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators
namespace WP.V5.Stage1.OtherDisjointPairs
open WP.External WP.Critical WP.RandomGeometry
open WP.RandomGeometry.PlanarCut

/-- In the actual tree, formal half-side degree counts distinct incident
original edges. The side witnesses exclude loops; no simple-graph
replacement or deletion of original edge labels is used. -/
lemma formal_degree_eq_rootDegree {n r : ℕ} (D : MulticurveCutData n r)
    (hcuts : ∀e,∃U,D.IsSide e U) (root : Fin D.components) :
    CutGraphData.degree D root=rootDegree D root := by
  classical
  let f : {q : Fin r×Fin 2 // D.edgeVertex q=root} → {e // e∈rootEdges D root} :=
    fun q => ⟨q.val.1,by
      rcases q with ⟨⟨e,s⟩,hq⟩
      simp only [rootEdges,Finset.mem_filter,Finset.mem_univ,true_and]
      fin_cases s
      · exact Or.inl hq
      · exact Or.inr hq⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨e,s⟩,hs⟩ ⟨⟨e',t⟩,ht⟩ he
    have he' : e=e' := congrArg Subtype.val he
    subst e'
    apply Subtype.ext
    congr 1
    fin_cases s <;> fin_cases t
    · rfl
    · exact False.elim ((endpoints_ne D hcuts e) (hs.trans ht.symm))
    · exact False.elim ((endpoints_ne D hcuts e) (ht.trans hs.symm))
    · rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨e,he⟩
    simp only [rootEdges,Finset.mem_filter,Finset.mem_univ,true_and] at he
    rcases he with he|he
    · exact ⟨⟨(e,0),he⟩,rfl⟩
    · exact ⟨⟨(e,1),he⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).trans (by simp [rootDegree])

/-- The sole superlinear source profile is genuinely the original ordered
2-edge planar star, with the actual cusp blocks. Euler determines the
positive-genus root, and actual edge deletion supplies every planar side. -/
theorem two_cap_profile_is_star {g n : ℕ} (D : MulticurveCutData n 2)
    (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components)
    (R : CutVertexPartition D.components 2 0 1) (hf : CutDataFitsPartition D R) :
    ∃k : Fin 2→ℕ,∃f : PlanarLabelBlocks n 2 k,
      Nonempty (MulticurveCutData.Isomorphism (generalPlanarStarCut g n 2 k f) D) := by
  have hQ : D.components=3 := by have h := R.components_eq;omega
  let root : Fin D.components := R.stableVertex 0
  have hzero : ∀c,c≠root → D.genus c=0 := by
    intro c hne
    obtain ⟨j,rfl⟩ := R.vertices.symm.surjective c
    rcases j with i|i
    · exact (hf.1 i).1
    · rcases i with i|i
      · exact Fin.elim0 i
      · have hi : i=0 := Subsingleton.elim _ _
        subst i
        exact False.elim (hne rfl)
  have hroot : D.genus root=g := by
    have hh := R.genus_sum (fun i => D.genus (R.stableVertex i))
    rw [partition_genus_recover D R hf] at hh
    simp only [Fin.sum_univ_one] at hh
    dsimp only [root]
    omega
  have hdegree : CutGraphData.degree D root=2 := by
    have hs := partition_slots D R hf
    simp only [Fin.sum_univ_one] at hs
    dsimp only [root]
    omega
  have hv : D.components=2+1 := hQ
  have hcuts : ∀e,∃U,D.IsSide e U := fun e =>
    ⟨_,WP.V5.Stage1.TreeSides.original_edge_side D hc hv e⟩
  have hplanar := WP.V5.Stage1.TreeSides.all_original_edges_planar D hc hv root hzero
  choose S hS using hplanar
  let k : Fin 2→ℕ := fun e => (S e).card
  obtain ⟨f,hf⟩ := exists_generalPlanarStar_iso D (show 1≤g by omega) k hc he
    (fun e => ⟨S e,hS e,rfl⟩) root hroot hzero
      ((formal_degree_eq_rootDegree D hcuts root).symm.trans hdegree)
  exact ⟨k,f,hf⟩

/-- Every remaining actual profile has u≤w. The excluded case is an
actual labelled planar star isomorphism, not an assigned profile tag. -/
theorem nonstar_profile_subleading {g n u v w : ℕ} (D : MulticurveCutData n 2)
    (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components)
    (R : CutVertexPartition D.components u v w) (hf : CutDataFitsPartition D R)
    (hnot : ¬∃k : Fin 2→ℕ,∃f : PlanarLabelBlocks n 2 k,
      Nonempty (MulticurveCutData.Isomorphism (generalPlanarStarCut g n 2 k f) D)) : u≤w := by
  by_contra h
  obtain ⟨_,rfl,rfl,rfl,_⟩ := only_superlinear_profile D hg hc he R hf (by omega)
  exact hnot (two_cap_profile_is_star D hg hc he R hf)

end WP.V5.Stage1.OtherDisjointPairs
