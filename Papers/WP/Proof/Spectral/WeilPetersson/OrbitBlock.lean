import Papers.WP.Proof.Spectral.WeilPetersson.OrbitPartition

/-! Every glued block has a spanning family of deleted edges. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

namespace DeletedPartition

variable (p : DeletedPartition D ι)

local notation "E" => internal (D := D) (ι := ι)

private theorem crossing {c : Fin p.size} (U : Finset (Fin D.components))
    (hne : U.Nonempty) (hU : U ⊆ p.block c)
    (hlt : U.card < (p.block c).card) :
    ∃ a ∈ U, ∃ b ∉ U, D.DeletedAdjacent ι a b := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hxy := (p.same x y).mp (((p.mem_block).mp (hU hx)).trans ((p.mem_block).mp hy).symm)
  by_contra hn
  have step (a b : Fin D.components) (ha : a ∈ U) (hab : D.DeletedAdjacent ι a b) :
      b ∈ U := by
    by_contra hb
    exact hn ⟨a,ha,b,hb,hab⟩
  apply hy'
  clear hy' hy
  induction hxy with
  | refl => exact hx
  | tail _ h ih => exact step _ _ ih h

private theorem internal_grows {U : Finset (Fin D.components)} {a b : Fin D.components}
    (ha : a ∈ U) (hb : b ∉ U) (hab : D.DeletedAdjacent ι a b) :
    (E U).card < (E (insert b U)).card := by
  classical
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨h,hd,h₀,h₁⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,hd,mem_insert_of_mem h₀,mem_insert_of_mem h₁⟩
  · intro h
    obtain ⟨i,hi,hs | hs⟩ := hab
    · have hm : i ∈ E (insert b U) :=
        mem_filter.mpr ⟨mem_univ _,hi,by simp [hs.1,hs.2,ha]⟩
      exact hb (hs.2 ▸ (mem_filter.mp (h hm)).2.2.2)
    · have hm : i ∈ E (insert b U) :=
        mem_filter.mpr ⟨mem_univ _,hi,by simp [hs.1,hs.2,ha]⟩
      exact hb (hs.2 ▸ (mem_filter.mp (h hm)).2.2.1)

theorem block_card_le (c : Fin p.size) : (p.block c).card ≤ (p.removed c).card + 1 := by
  classical
  let S := (p.block c).powerset.filter (fun U => U.card ≤ (E U).card + 1)
  obtain ⟨a,ha⟩ := p.block_nonempty c
  have hs : {a} ∈ S := by simp [S,ha]
  obtain ⟨U,hU,hmax⟩ := exists_max_image S card ⟨_,hs⟩
  have hne : U.Nonempty := card_pos.mp (by simpa using hmax _ hs)
  obtain ⟨hsub,hbound⟩ := mem_filter.mp hU
  have hinc := mem_powerset.mp hsub
  by_cases he : U = p.block c
  · rw [he, p.internal_block c] at hbound
    exact hbound
  have hlt : U.card < (p.block c).card :=
    card_lt_card ⟨hinc,fun h => he (Subset.antisymm hinc h)⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := p.crossing U hne hinc hlt
  have hyc : y ∈ p.block c :=
    (p.mem_block).mpr (((p.same _ _).mpr (.single hxy)).symm.trans ((p.mem_block).mp (hinc hx)))
  have hc := card_insert_of_notMem hy
  have hmore : insert y U ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hyc hinc),?_⟩
    have hh := internal_grows hx hy hxy
    omega
  have := hmax _ hmore
  omega

end DeletedPartition

end WP.External.MulticurveCutData
