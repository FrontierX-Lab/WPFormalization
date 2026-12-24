import Papers.WP.Proof.Combinatorics.TwoRootLeading.Injection

/-! Every pair of original attachment slots gives one actual leading tree.
The two roots remain ordered and the two connector edges stay distinct. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootLeading
open Set WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.RootedLeading WP.V5.Stage1.CarrierCut WP.V5.Stage1.CutClassified

private def bridgeBlocks {k : ℕ} (B : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  insert B ((Finset.univ \ B).image fun i => {i})

private def bridgePattern {k : ℕ} (B : Finset (Fin k)) (hB : B.Nonempty) : SlotPattern k where
  pairs := ∅
  blocks := bridgeBlocks B
  pair_card := by simp
  hasExterior := ⟨B, Finset.mem_insert_self _ _⟩
  block_nonempty b hb := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hB
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.singleton_nonempty _
  pairs_disjoint := by simp
  pair_block_disjoint := by simp
  blocks_disjoint := by
    intro b hb c hc hne
    rcases Finset.mem_insert.mp hb with rfl | hb <;> rcases Finset.mem_insert.mp hc with rfl | hc
    · exact (hne rfl).elim
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hi).2
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hi).2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.disjoint_singleton.mpr (fun h => hne (congrArg _ h))
  covers := by
    ext i
    simp only [Finset.biUnion_empty,Finset.empty_union,Finset.mem_univ,iff_true]
    apply Finset.mem_biUnion.mpr
    by_cases hi : i ∈ B
    · exact ⟨B,Finset.mem_insert_self _ _,hi⟩
    · refine ⟨{i},Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,?_ ,rfl⟩),Finset.mem_singleton_self i⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩

variable {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
local notation "S" => twoRootSkeleton p (Equiv.refl _)

private theorem no_root_internal_edges (hPairs : p.pairs = ∅) :
    (S).emptyCuspData.internalEdges (roots p) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨z,rfl⟩ := (edgeLab p).surjective e
  rcases z with z | z
  · exact Finset.notMem_empty _ (by simpa only [hPairs] using z.property)
  · have h := (Finset.mem_filter.mp he).2.2
    change (S).edgeVertex (edgeLab p (Sum.inr z),1) ∈ roots p at h
    rw [external_second_vertex] at h
    exact outside_not_roots p (blockOf p z) h

private theorem slot_to_outer_adjacent (hPairs : p.pairs = ∅)
    (b : Block p) (i : Fin (k1+k2)) (hi : i ∈ b.val) :
    (S).emptyCuspData.AdjacentWithin Finset.univ
      (if i.val < k1 then selectedRoots p 0 else selectedRoots p 1)
      (Fin.castSucc (outer p b)) := by
  let u : {i // i ∈ p.externalSlots} := ⟨i,by simp [SlotPattern.externalSlots,hPairs]⟩
  have hu : blockOf p u = b := blockOf_eq_of_mem p u b hi
  refine ⟨Finset.mem_univ _,Finset.mem_univ _,edgeLab p (Sum.inr u),Or.inl ⟨?_,?_⟩⟩
  · exact external_first_vertex p u
  · change (S).edgeVertex (edgeLab p (Sum.inr u),1) = Fin.castSucc (outer p b)
    rw [external_second_vertex,hu]

private theorem bridge_connected (hPairs : p.pairs = ∅)
    (b : Block p) (i : Fin k1) (j : Fin k2)
    (hi : Fin.castAdd k2 i ∈ b.val) (hj : Fin.natAdd k1 j ∈ b.val) : (S).Connected := by
  let D := (S).emptyCuspData
  let rel := D.AdjacentWithin Finset.univ
  have hSym : ∀ ⦃x y⦄, rel x y → rel y x := by
    rintro x y ⟨hx,hy,e,h|h⟩
    · exact ⟨hy,hx,e,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨hy,hx,e,Or.inl ⟨h.2,h.1⟩⟩
  let v := Fin.castSucc (outer p b)
  have h0 : rel (selectedRoots p 0) v := by
    simpa only [Fin.val_castAdd,ite_eq_left i.isLt] using slot_to_outer_adjacent p hPairs b _ hi
  have h1 : rel (selectedRoots p 1) v := by
    have hN : ¬ (k1 + j.val < k1) := by omega
    simpa only [Fin.val_natAdd,ite_eq_right hN] using slot_to_outer_adjacent p hPairs b _ hj
  have pathToBridge (w : Fin (Fintype.card (Vertex p)+1)) : Relation.ReflTransGen rel w v := by
    by_cases hw : w ∈ roots p
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact .single h0
      · rw [Finset.mem_singleton] at hw
        rw [hw]
        exact .single h1
    · obtain ⟨c,rfl⟩ := outside_eq_outer p w hw
      obtain ⟨u,hu⟩ := p.block_nonempty c.val c.property
      have h := slot_to_outer_adjacent p hPairs c u hu
      by_cases hs : u.val < k1
      · rw [ite_eq_left hs] at h
        exact (Relation.ReflTransGen.single (hSym h)).trans (.single h0)
      · rw [ite_eq_right hs] at h
        exact (Relation.ReflTransGen.single (hSym h)).trans (.single h1)
  have reverse {x y} (h : Relation.ReflTransGen rel x y) : Relation.ReflTransGen rel y x := by
    induction h with
    | refl => exact .refl
    | tail _ hyz ih => exact (Relation.ReflTransGen.single (hSym hyz)).trans ih
  refine ⟨⟨v,Finset.mem_univ _⟩,fun x _ y _ => ?_⟩
  exact (pathToBridge x).trans (reverse (pathToBridge y))

private theorem bridge_candidate (hPairs : p.pairs = ∅)
    (b : Block p) (hTwo : b.val.card = 2)
    (hOther : ∀ c : Block p, c ≠ b → c.val.card = 1) :
    Fin.castSucc (outer p b) ∈ leadingCandidates S (roots p) (fun _ => 0) := by
  let U := roots p
  let v := Fin.castSucc (outer p b)
  let a := parentGenus v 1
  have hv : v ∉ U := outside_not_roots p b
  have hV : (S).degree v = 2 := (outside_degree p b).trans hTwo
  have hD (w : Fin (Fintype.card (Vertex p)+1)) (hw : w ∉ U) (hwv : w ≠ v) :
      (S).degree w = 1 := by
    obtain ⟨c,rfl⟩ := outside_eq_outer p w hw
    rw [outside_degree]
    exact hOther c (fun h => hwv (congrArg (fun d => Fin.castSucc (outer p d)) h))
  have hs (w : Fin (Fintype.card (Vertex p)+1)) :
      slotCount (baseCut S a) w = (S).degree w := (degree_eq_base_slots S a w).symm
  have hOne : oneCaps S U a = (Finset.univ \ U).erase v := by
    ext w
    simp only [oneCaps,degreeOneCaps,CarrierCut.outsideVertices,Finset.mem_erase,Finset.mem_filter,
      Finset.mem_sdiff,Finset.mem_univ,true_and,hs]
    change (¬ w ∈ U ∧ a w = 0 ∧ (S).degree w = 1) ↔ w ≠ v ∧ ¬ w ∈ U
    by_cases hw : w ∈ U
    · simp [hw]
    · by_cases he : w=v
      · subst w
        simp [a,parentGenus,hv]
      · simp [hw,he,a,parentGenus,hD w hw he]
  have hZero : twoCaps S U a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hwU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hG : a w = 0 := (Finset.mem_filter.mp hw).2.1
    have hDeg : slotCount (baseCut S a) w = 2 := (Finset.mem_filter.mp hw).2.2
    have he : w ≠ v := by intro h; simp [a,parentGenus,h] at hG
    rw [hs,hD w hwU he] at hDeg
    omega
  have hStable : stableOutside S U a = {v} := by
    ext w
    simp only [stableOutside,stableVertices,CarrierCut.outsideVertices,Finset.mem_filter,Finset.mem_sdiff,
      Finset.mem_univ,true_and,Finset.mem_singleton,hs]
    change (¬ w ∈ U ∧ WP.Stable (a w) ((S).degree w)) ↔ w = v
    by_cases hw : w=v
    · simp [hw,hv,a,parentGenus,hV,WP.Stable]
    · by_cases hwU : w ∈ U
      · simp [hw,hwU]
      · simp [hw,hwU,a,parentGenus,hD w hwU hw,WP.Stable]
  have hBlock : p.blocks.card + 1 = k1+k2 := by
    have hSum := CutSlot.exterior_degree_sum p
    simp only [SlotPattern.selfPairs,hPairs,Finset.card_empty,mul_zero,Nat.sub_zero] at hSum
    rw [← Finset.sum_erase_add _ _ b.property, hTwo] at hSum
    have hs' : (∑ c ∈ p.blocks.erase b.val,c.card) = (p.blocks.erase b.val).card := by
      calc
        _ = ∑ _c ∈ p.blocks.erase b.val,1 := by
          apply Finset.sum_congr rfl
          intro c hc
          have h := Finset.mem_erase.mp hc
          exact hOther ⟨c,h.2⟩ (fun hEq => h.1 (congrArg Subtype.val hEq))
        _ = _ := by simp
    rw [hs'] at hSum
    have hC := Finset.card_erase_add_one b.property
    omega
  have hOuter : (Finset.univ \ U).card = p.blocks.card := by
    have hVCount := source_vertex_count p
    have hEq := Finset.card_sdiff_of_subset (Finset.subset_univ U)
    simp only [Finset.card_univ,Fintype.card_fin,show U.card=2 from roots_card p] at hEq
    change Fintype.card (Vertex p) = 1+p.blocks.card at hVCount
    omega
  have hCap : (oneCaps S U a).card + U.card = k1+k2 := by
    have h := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,hv⟩)
    rw [hOne,show U.card=2 from roots_card p]
    omega
  have hInternal := no_root_internal_edges p hPairs
  have hSlots := carrierSlots_eq_edges_add_internal (S).emptyCuspData U (edge_cover p)
  simp only [U,hInternal,Finset.card_empty,Nat.add_zero] at hSlots
  have hEdges : Fintype.card p.Edge = k1+k2 := by
    rw [SlotPattern.edge_count, SlotPattern.selfPairs, hPairs, Finset.card_empty, Nat.sub_zero]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hv,?_⟩
  change OriginalLeading S U (fun _ => 0) a
  unfold OriginalLeading
  refine ⟨by simp,by simp [hZero],by simp [hStable],by simp [U,hInternal],?_⟩
  rw [hSlots]
  exact hEdges.trans hCap.symm

/-- The literal leading cut list contains every pair of prescribed exterior
attachments, with its unique physical bridge block and all remaining caps. -/
theorem encode_surjective : Function.Surjective (encode (k1:=k1) (k2:=k2)) := by
  intro s
  let i := Fin.castAdd k2 s.1
  let j := Fin.natAdd k1 s.2
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    change s.1.val = k1 + s.2.val at he
    have := s.1.isLt
    omega
  let B : Finset (Fin (k1+k2)) := {i,j}
  let p := bridgePattern B ⟨i,Finset.mem_insert_self _ _⟩
  let b : Block p := ⟨B,Finset.mem_insert_self _ _⟩
  have hOther : ∀ c : Block p, c ≠ b → c.val.card = 1 := by
    intro c hc
    have hp : c.val ∈ insert B ((Finset.univ \ B).image fun i => {i}) := c.property
    rcases Finset.mem_insert.mp hp with he | hp
    · exact (hc (Subtype.ext he)).elim
    · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hp
      rw [←hu,Finset.card_singleton]
  have hConn := bridge_connected p rfl b s.1 s.2 (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let x : LeadingIndex k1 k2 := ⟨⟨p,hConn⟩,⟨_,
    bridge_candidate p rfl b (Finset.card_pair hij) hOther⟩⟩
  obtain ⟨hb,_,_,hCode⟩ := encode_spec x
  have he : ({Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2} : Finset _) = B := by
    have hOut := Fin.castSucc_inj.mp hCode.symm
    exact congrArg Subtype.val (Sum.inr.inj ((vertexLab p).injective hOut))
  have hLeft : Fin.castAdd k2 (encode x).1 = i := by
    have h := Finset.mem_insert_self (Fin.castAdd k2 (encode x).1) {Fin.natAdd k1 (encode x).2}
    rw [he] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact h
    · have hv := congrArg Fin.val (Finset.mem_singleton.mp h)
      change (encode x).1.val = k1 + s.2.val at hv
      have := (encode x).1.isLt
      omega
  have hRight : Fin.natAdd k1 (encode x).2 = j := by
    have h : Fin.natAdd k1 (encode x).2 ∈
        ({Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2} : Finset _) := by simp
    rw [he] at h
    rcases Finset.mem_insert.mp h with h | h
    · have hv := congrArg Fin.val h
      change k1 + (encode x).2.val = s.1.val at hv
      have := s.1.isLt
      omega
    · exact Finset.mem_singleton.mp h
  refine ⟨x,Prod.ext (Fin.ext (congrArg (fun z : Fin (k1+k2) => z.val) hLeft)) (Fin.ext ?_)⟩
  have h := congrArg Fin.val hRight
  change k1 + (encode x).2.val = k1 + s.2.val at h
  omega

/-- The catalogue has exactly one entry per ordered pair of attachment
slots, without a symmetry factor. -/
def leadingAttachmentEquiv (k1 k2 : ℕ) : LeadingIndex k1 k2 ≃ Fin k1 × Fin k2 :=
  Equiv.ofBijective encode ⟨encode_injective,encode_surjective⟩

end WP.V5.Stage1.TwoRootLeading
