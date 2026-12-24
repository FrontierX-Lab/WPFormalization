import Papers.WP.Proof.Combinatorics.TwoRootLeading.Shape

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

variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

def slotColour (i:Fin (k1+k2)):Bool := if i.val<k1 then false else true

def blockColour (b:Block p):Bool :=
  slotColour (b.val.min' (p.block_nonempty b.val b.property))

def vertexColour : Fin (Fintype.card (Vertex p)+1)→Bool :=
  Fin.lastCases true (fun w=>Sum.elim (fun _=>false) (blockColour p) ((vertexLab p).symm w))

theorem vertexColour_first : vertexColour p (selectedRoots p 0)=false := by
  simp [vertexColour,selectedRoots,root]

theorem vertexColour_second : vertexColour p (selectedRoots p 1)=true := by
  simp [vertexColour,selectedRoots]

theorem vertexColour_outer (b:Block p):
    vertexColour p (Fin.castSucc (outer p b))=blockColour p b := by
  simp [vertexColour,outer]

theorem nominal_lab_external (i:{i // i∈p.externalSlots}):
    (nominalLab p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _) i.val).val=
      (edgeLab p (Sum.inr i),0) := by
  change (labData p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) i.val).val=_
  exact labData_external p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) i

theorem external_first_vertex (i:{i // i∈p.externalSlots}):
    (S2).edgeVertex (edgeLab p (Sum.inr i),0)=
      if i.val.val<k1 then selectedRoots p 0 else selectedRoots p 1 := by
  let E0:=nominalCut p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let col:=nominalSideColour p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let cusp:({i:Fin 0 // E0.cuspVertex i=root p}→Fin 2):=fun i=>Fin.elim0 i.val
  let q:Fin (Fintype.card p.Edge)×Fin 2:=(edgeLab p (Sum.inr i),0)
  have hq:E0.edgeVertex q=root p := (skeleton_external p i).1
  have hl:nominalLab p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _) i.val=⟨q,hq⟩ :=
    Subtype.ext (nominal_lab_external p i)
  have hc:col ⟨q,hq⟩=if i.val.val<k1 then 0 else 1 := by
    rw [←hl]
    exact nominalSideColour_lab p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _) i.val
  change (if h:E0.edgeVertex q=root p then
    if col ⟨q,h⟩=0 then Fin.castSucc (root p) else Fin.last E0.components
    else Fin.castSucc (E0.edgeVertex q))=_
  rw [dite_eq_left hq,hc]
  by_cases hi:i.val.val<k1
  · simp [hi,selectedRoots]
  · simp [hi,selectedRoots,E0,nominalCut,WP.V5.CutEdgeReindex.edgePullback,CutSkeleton.cutData]

theorem external_second_vertex (i:{i // i∈p.externalSlots}):
    (S2).edgeVertex (edgeLab p (Sum.inr i),1)=Fin.castSucc (outer p (blockOf p i)) := by
  let E0:=nominalCut p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let col:=nominalSideColour p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) (Equiv.refl _)
  let cusp:({i:Fin 0 // E0.cuspVertex i=root p}→Fin 2):=fun i=>Fin.elim0 i.val
  have hq:E0.edgeVertex (edgeLab p (Sum.inr i),1)=outer p (blockOf p i) :=
    (skeleton_external p i).2
  have hn:E0.edgeVertex (edgeLab p (Sum.inr i),1)≠root p := by
    rw [hq]
    exact outer_ne_root p (blockOf p i)
  change (splitRoot E0 (root p) 0 0 col cusp).edgeVertex (edgeLab p (Sum.inr i),1)=_
  rw [splitRoot_edge_other E0 (root p) 0 0 col cusp _ hn,hq]

theorem connected_colour_eq {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
    (colour:Fin q→Bool)(he:∀e:Fin r,colour (S.edgeVertex (e,0))=colour (S.edgeVertex (e,1)))
    (a b:Fin q):colour a=colour b := by
  have hp:=hS.2 a (Finset.mem_univ _) b (Finset.mem_univ _)
  have hstep:∀x y,S.emptyCuspData.AdjacentWithin Finset.univ x y→colour x=colour y := by
    rintro x y ⟨_,_,e,h|h⟩
    · exact (congrArg colour h.1).symm.trans ((he e).trans (congrArg colour h.2))
    · exact (congrArg colour h.1).symm.trans ((he e).symm.trans (congrArg colour h.2))
  induction hp with
  | refl => rfl
  | tail hxy hyz ih => exact ih.trans (hstep _ _ hyz)

/-- Actual original graph connectedness prevents every block from carrying
only one slot colour when there are no internal pairs. -/
theorem connected_exists_mixed_block (hConn:(S2).Connected)(hPairs:p.pairs=∅):
    ∃b:Block p,∃i:Fin k1,∃j:Fin k2,
      Fin.castAdd k2 i∈b.val ∧ Fin.natAdd k1 j∈b.val := by
  by_contra hn
  have hmono:∀b:Block p,∀i∈b.val,∀j∈b.val,slotColour i=slotColour j := by
    intro b i hi j hj
    by_cases hi0:i.val<k1 <;> by_cases hj0:j.val<k1
    · simp [slotColour,hi0,hj0]
    · let a:Fin k1:=⟨i.val,hi0⟩
      let c:Fin k2:=⟨j.val-k1,by have:=j.isLt;omega⟩
      have ha:Fin.castAdd k2 a=i:=Fin.ext rfl
      have hc:Fin.natAdd k1 c=j:=by apply Fin.ext;dsimp [c];omega
      exact (hn ⟨b,a,c,ha ▸ hi,hc ▸ hj⟩).elim
    · let a:Fin k1:=⟨j.val,hj0⟩
      let c:Fin k2:=⟨i.val-k1,by have:=i.isLt;omega⟩
      have ha:Fin.castAdd k2 a=j:=Fin.ext rfl
      have hc:Fin.natAdd k1 c=i:=by apply Fin.ext;dsimp [c];omega
      exact (hn ⟨b,a,c,ha ▸ hj,hc ▸ hi⟩).elim
    · simp [slotColour,hi0,hj0]
  have hedge:∀e:Fin (Fintype.card p.Edge),
      vertexColour p ((S2).edgeVertex (e,0))=vertexColour p ((S2).edgeVertex (e,1)) := by
    intro e
    obtain ⟨a,rfl⟩:=(edgeLab p).surjective e
    rcases a with s|i
    · have hm:s.val∈(∅:Finset (Finset (Fin (k1+k2)))):=by
        simpa only [hPairs] using s.property
      exact (Finset.notMem_empty _ hm).elim
    · rw [external_first_vertex,external_second_vertex,vertexColour_outer]
      have hm:=hmono (blockOf p i)
        ((blockOf p i).val.min' (p.block_nonempty _ (blockOf p i).property))
        (Finset.min'_mem _ _) i.val (blockOf_mem p i)
      by_cases hi:i.val.val<k1
      · simpa only [ite_eq_left hi,vertexColour_first,blockColour,slotColour] using hm.symm
      · simpa only [ite_eq_right hi,vertexColour_second,blockColour,slotColour] using hm.symm
  have hh:=connected_colour_eq (S2) hConn (vertexColour p) hedge (selectedRoots p 0) (selectedRoots p 1)
  rw [vertexColour_first,vertexColour_second] at hh
  contradiction

/-- The ONLY two-slot block contains exactly one slot from each ORIGINAL
ordered root. Every other block is its original singleton. -/
theorem candidate_cross_shape (hConn:(S2).Connected)
    (v:Fin (Fintype.card (Vertex p)+1))
    (hv:v∈leadingCandidates (S2) (roots p) (fun _=>0)):
    ∃i:Fin k1,∃j:Fin k2,
      ∃hb:{Fin.castAdd k2 i,Fin.natAdd k1 j}∈p.blocks,
      p.pairs=∅ ∧
      (∀c∈p.blocks,c≠{Fin.castAdd k2 i,Fin.natAdd k1 j}→c.card=1) ∧
      v=Fin.castSucc (outer p ⟨{Fin.castAdd k2 i,Fin.natAdd k1 j},hb⟩) := by
  have hPairs:=candidate_pairs_empty p v hv
  obtain ⟨b,hvB,hBcard,hOther⟩:=candidate_block p hConn v hv
  obtain ⟨c,i,j,hi,hj⟩:=connected_exists_mixed_block p hConn hPairs
  have hne:Fin.castAdd k2 i≠Fin.natAdd k1 j := by
    intro he
    have hh:=congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
    have:=i.isLt
    omega
  have hcb:c=b := by
    by_contra hn
    have hc:=(hOther c hn).le
    exact hne (Finset.card_le_one.mp hc _ hi _ hj)
  have hsub:{Fin.castAdd k2 i,Fin.natAdd k1 j}⊆b.val := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx|hx
    · simpa only [hx,hcb] using hi
    · simpa only [Finset.mem_singleton.mp hx,hcb] using hj
  have hEq:{Fin.castAdd k2 i,Fin.natAdd k1 j}=b.val :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [Finset.card_pair hne] using hBcard.le)
  have hm:{Fin.castAdd k2 i,Fin.natAdd k1 j}∈p.blocks := hEq.symm ▸ b.property
  refine ⟨i,j,hm,hPairs,?_,?_⟩
  · intro d hd hdb
    exact hOther ⟨d,hd⟩ (fun he=>hdb ((congrArg Subtype.val he).trans hEq.symm))
  · rw [hvB]
    congr 2
    exact Subtype.ext hEq.symm

theorem blocks_recovered_from_double (hPairs:p.pairs=∅)
    (B:Finset (Fin (k1+k2)))(hB:B∈p.blocks)
    (hOther:∀c∈p.blocks,c≠B→c.card=1):
    p.blocks=insert B ((Finset.univ\B).image (fun i=>{i})) := by
  ext c
  constructor
  · intro hc
    by_cases he:c=B
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp (hOther c hc he)
      have hn:i∉B := by
        intro him
        have hd:=p.blocks_disjoint hc hB he
        exact Finset.disjoint_left.mp hd (by simp [hi]) him
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,hi.symm⟩))
  · intro hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact hB
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hc
      have hn:= (Finset.mem_sdiff.mp hi).2
      have he:i∈p.externalSlots := by simp [SlotPattern.externalSlots,hPairs]
      obtain ⟨d,hd,hid⟩:=external_in_block p ⟨i,he⟩
      have hne:d≠B := by intro h;exact hn (h ▸ hid)
      obtain ⟨j,hj⟩:=Finset.card_eq_one.mp (hOther d hd hne)
      have hij:i=j := by simpa only [hj,Finset.mem_singleton] using hid
      simpa only [hj,hij] using hd

theorem slotPattern_ext {k:ℕ}(p q:SlotPattern k)
    (hp:p.pairs=q.pairs)(hb:p.blocks=q.blocks):p=q := by
  cases p
  cases q
  cases hp
  cases hb
  rfl

/-- These are exactly the connected original two-root patterns with their
actual leading candidate, with no root-swap or flip quotient. -/
abbrev LeadingIndex (k1 k2:ℕ) :=
  Σp:{p:SlotPattern (k1+k2) // (twoRootSkeleton p (Equiv.refl _)).Connected},
    {v:Fin (Fintype.card (Vertex p.val)+1) //
      v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)}

theorem exists_code_pair (x:LeadingIndex k1 k2):
    ∃a:Fin k1×Fin k2,
      ∃hb:{Fin.castAdd k2 a.1,Fin.natAdd k1 a.2}∈x.1.val.blocks,
      x.1.val.pairs=∅ ∧
      (∀c∈x.1.val.blocks,c≠{Fin.castAdd k2 a.1,Fin.natAdd k1 a.2}→c.card=1) ∧
      x.2.val=Fin.castSucc (outer x.1.val
        ⟨{Fin.castAdd k2 a.1,Fin.natAdd k1 a.2},hb⟩) := by
  obtain ⟨i,j,h⟩:=candidate_cross_shape x.1.val x.1.property x.2.val x.2.property
  exact ⟨(i,j),h⟩

def encode (x:LeadingIndex k1 k2):Fin k1×Fin k2 := (exists_code_pair x).choose

theorem encode_spec (x:LeadingIndex k1 k2):
    ∃hb:{Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2}∈x.1.val.blocks,
    x.1.val.pairs=∅ ∧
    (∀c∈x.1.val.blocks,c≠{Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2}→c.card=1) ∧
    x.2.val=Fin.castSucc (outer x.1.val
      ⟨{Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2},hb⟩) :=
  (exists_code_pair x).choose_spec

theorem encode_injective : Function.Injective (encode (k1:=k1) (k2:=k2)) := by
  intro x y hxy
  obtain ⟨⟨p,hp⟩,⟨v,hv⟩⟩:=x
  obtain ⟨⟨q,hq⟩,⟨w,hw⟩⟩:=y
  let x:LeadingIndex k1 k2:=⟨⟨p,hp⟩,⟨v,hv⟩⟩
  let y:LeadingIndex k1 k2:=⟨⟨q,hq⟩,⟨w,hw⟩⟩
  obtain ⟨hBx,hxPairs,hxOther,hxRoot⟩:=encode_spec x
  obtain ⟨hBy,hyPairs,hyOther,hyRoot⟩:=encode_spec y
  have he:encode x=encode y:=hxy
  have hblocks:p.blocks=q.blocks := by
    rw [blocks_recovered_from_double p hxPairs _ hBx hxOther,
      blocks_recovered_from_double q hyPairs _ hBy hyOther,he]
  have hpq:p=q:=slotPattern_ext p q (hxPairs.trans hyPairs.symm) hblocks
  cases hpq
  have hvw:v=w := by
    have hxv:=hxRoot
    have hyv:=hyRoot
    change v=_ at hxv
    change w=_ at hyv
    rw [hxv,hyv]
    apply congrArg Fin.castSucc
    apply congrArg (outer p)
    apply Subtype.ext
    exact congrArg (fun a:Fin k1×Fin k2=>{Fin.castAdd k2 a.1,Fin.natAdd k1 a.2}) he
  cases hvw
  rfl

/-- The exact coefficient-one finite bound: the two roots are ordered and
each candidate is charged to ONE pair of original slot labels, with no 2. -/
theorem leading_index_embedding (k1 k2:ℕ):
    Nonempty ((Σp:{p:SlotPattern (k1+k2) //
      (twoRootSkeleton p (Equiv.refl _)).Connected},
      {v:Fin (Fintype.card (Vertex p.val)+1) //
        v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _))
          {selectedRoots p.val 0,selectedRoots p.val 1} (fun _=>0)}) ↪ (Fin k1×Fin k2)) :=
  ⟨⟨encode,encode_injective⟩⟩

end WP.V5.Stage1.TwoRootLeading
