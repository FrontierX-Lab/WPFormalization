import Papers.WP.Proof.Combinatorics.TwoRootLeading.Structure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootLeading
open Set WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ProfileNonleading WP.V5.ExteriorSource

theorem split_other_edge_iff {n r:ℕ}(E:MulticurveCutData n r)(w:Fin E.components)
    (h0 h1:ℕ)(s:CarrierSide E w→Fin 2)(c:{i:Fin n // E.cuspVertex i=w}→Fin 2)
    (v:Fin E.components)(hv:v≠w)(q:Fin r×Fin 2):
    (splitRoot E w h0 h1 s c).edgeVertex q=Fin.castSucc v↔E.edgeVertex q=v := by
  by_cases h:E.edgeVertex q=w
  · simp only [splitRoot,dite_eq_left h]
    split_ifs
    · simp_all
    · constructor
      · intro he;exact (Fin.castSucc_ne_last v he.symm).elim
      · intro he;exact (hv (he.symm.trans h)).elim
  · simp [splitRoot,h]

variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

theorem outside_edge_iff (b:Block p)(q:Fin (Fintype.card p.Edge)×Fin 2):
    (S2).edgeVertex q=Fin.castSucc (outer p b)↔(skeleton p).edgeVertex q=outer p b := by
  let E0:=nominalCut p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let col:=nominalSideColour p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let cusp:({i:Fin 0 // E0.cuspVertex i=root p}→Fin 2):=fun i=>Fin.elim0 i.val
  change (splitRoot E0 (root p) 0 0 col cusp).edgeVertex q=Fin.castSucc (outer p b)↔
    E0.edgeVertex q=outer p b
  exact split_other_edge_iff E0 (root p) 0 0 col cusp (outer p b) (outer_ne_root p b) q

/-- Every exterior degree is the actual cardinality of the original block,
unchanged when the one bookkeeping root is split into its two labelled roots. -/
theorem outside_degree (b:Block p):(S2).degree (Fin.castSucc (outer p b))=b.val.card := by
  rw [←exterior_degree p b]
  change Fintype.card {q:Fin (Fintype.card p.Edge)×Fin 2 //
      (S2).edgeVertex q=Fin.castSucc (outer p b)}=
    Fintype.card {q:Fin (Fintype.card p.Edge)×Fin 2 //
      (skeleton p).edgeVertex q=outer p b}
  exact Fintype.card_congr (Equiv.subtypeEquivRight (outside_edge_iff p b))

theorem outside_not_roots (b:Block p):Fin.castSucc (outer p b)∉roots p := by
  intro h
  rcases Finset.mem_insert.mp h with h0|h1
  · have he:outer p b=root p:=Fin.castSucc_inj.mp h0
    exact outer_ne_root p b he
  · have he:Fin.castSucc (outer p b)=Fin.last (Fintype.card (Vertex p)):=
      Finset.mem_singleton.mp h1
    exact Fin.castSucc_ne_last (outer p b) he

theorem outside_eq_outer (v:Fin (Fintype.card (Vertex p)+1))(hv:v∉roots p):
    ∃b:Block p,v=Fin.castSucc (outer p b) := by
  have haux : ∀v:Fin (Fintype.card (Vertex p)+1),v∉roots p→
      ∃b:Block p,v=Fin.castSucc (outer p b) := by
    intro v
    refine Fin.lastCases ?_ (fun w=>?_) v
    · intro hn
      exact (hn (by simp [roots])).elim
    · intro hn
      rcases h:(vertexLab p).symm w with u|b
      · have he:w=root p := by
          have hh:=congrArg (vertexLab p) h
          cases u
          simpa only [Equiv.apply_symm_apply,root] using hh
        exact (hn (by simp [he,roots])).elim
      · refine ⟨b,?_⟩
        apply congrArg Fin.castSucc
        have hh:=congrArg (vertexLab p) h
        simpa only [Equiv.apply_symm_apply,outer] using hh
  exact haux v hv

/-- The genuine candidate is one exterior two-slot block. -/
theorem candidate_block (hConn:(S2).Connected)
    (v:Fin (Fintype.card (Vertex p)+1))
    (hv:v∈leadingCandidates (S2) (roots p) (fun _=>0)):
    ∃b:Block p,v=Fin.castSucc (outer p b) ∧ b.val.card=2 ∧
      ∀c:Block p,c≠b→c.val.card=1 := by
  obtain ⟨b,hb⟩:=outside_eq_outer p v (candidate_outside (S2) (roots p) (fun _=>0) v hv)
  have hd:=candidate_root_degree (S2) hConn (roots p) (roots_nonempty p)
    (fun _=>0) (edge_cover p) v hv
  have hc:b.val.card=2 := by
    rw [hb,outside_degree,roots_card] at hd
    exact hd
  refine ⟨b,hb,hc,?_⟩
  intro c hne
  have hcv:Fin.castSucc (outer p c)≠v := by
    intro he
    have houter:outer p c=outer p b:=Fin.castSucc_inj.mp (he.trans hb)
    have hcb:c=b:=Sum.inr.inj ((vertexLab p).injective houter)
    exact hne hcb
  have hh:=candidate_other_degree_one (S2) hConn (roots p) (roots_nonempty p)
    (fun _=>0) v hv (Fin.castSucc (outer p c)) (outside_not_roots p c) hcv
  rwa [outside_degree] at hh

end WP.V5.Stage1.TwoRootLeading
