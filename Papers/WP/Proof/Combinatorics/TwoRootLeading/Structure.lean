import Papers.WP.Proof.Local.TwoRootSkeleton.RootSides
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Combinatorics.LeadingCandidates.Degrees
import Papers.WP.Proof.Local.ExteriorAllocation.Slots

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootLeading
open Set WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.JointPositiveKernel WP.V5.ExteriorSource

variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

/-- The original two SELECTED roots remain ordered. -/
def roots : Finset (Fin (Fintype.card (Vertex p)+1)) :=
  {selectedRoots p 0,selectedRoots p 1}

theorem roots_nonempty : (roots p).Nonempty := by simp [roots]

theorem roots_card : (roots p).card=2 := by
  simp [roots]

/-- Reuse the already proved actual independent decoder edge cover. -/
theorem edge_cover : ∀e:Fin (Fintype.card p.Edge),
    (S2).edgeVertex (e,0)∈roots p ∨ (S2).edgeVertex (e,1)∈roots p := by
  intro e
  obtain ⟨b,i,hi⟩:=independent_two_root_edge_cover p (Equiv.refl _) e
  have hm:selectedRoots p i∈roots p := by fin_cases i <;> simp [roots]
  fin_cases b
  · exact Or.inl (hi ▸ hm)
  · exact Or.inr (hi ▸ hm)

theorem candidate_pairs_empty (v:Fin (Fintype.card (Vertex p)+1))
    (hv:v∈leadingCandidates S2 (roots p) (fun _=>0)):p.pairs=∅ := by
  have hcard:=(Finset.mem_filter.mp hv).2.2.2.2.2.1
  have hempty:(S2).emptyCuspData.internalEdges (roots p)=∅ := Finset.card_eq_zero.mp hcard
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  let e:=edgeLab p (Sum.inl ⟨s,hs⟩)
  have hbase (b:Fin 2):
      (nominalCut p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)).edgeVertex (e,b)=root p := by
    simp [nominalCut,WP.V5.CutEdgeReindex.edgePullback,skeleton,CutSkeleton.cutData,e,rawVertex,root]
  let E0:=nominalCut p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let col:=nominalSideColour p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let cusp:({i:Fin 0 // E0.cuspVertex i=root p}→Fin 2):=fun i=>Fin.elim0 i.val
  have hside (b:Fin 2):(S2).edgeVertex (e,b)∈roots p := by
    change (splitRoot E0 (root p) 0 0 col cusp).edgeVertex (e,b)∈roots p
    have h0:E0.edgeVertex (e,b)=root p:=hbase b
    simp only [splitRoot]
    split_ifs <;> simp_all [roots,selectedRoots,E0,nominalCut,
      WP.V5.CutEdgeReindex.edgePullback,CutSkeleton.cutData]
  have hm:e∈(S2).emptyCuspData.internalEdges (roots p) := by
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hside 0,hside 1⟩
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

end WP.V5.Stage1.TwoRootLeading
