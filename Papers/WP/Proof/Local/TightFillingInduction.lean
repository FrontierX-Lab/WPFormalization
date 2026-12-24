import Papers.WP.Proof.Local.TightFillingPatch

/-! Finite filling with all original loop values retained. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.TightFill
open Set _root_.Topology Hatcher.VanKampen FundamentalGroup

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem connected_restrict {U V : Set X} (h : V ⊆ U) (hp : IsPathConnected V) :
    IsPathConnected ((Subtype.val : U → X) ⁻¹' V) := by
  let s := (Subtype.val : U → X) ⁻¹' V
  let e := (IsEmbedding.subtypeVal (p := fun x => x ∈ U)).homeomorphImage s
  have he : Subtype.val '' s = V := Set.image_preimage_eq_of_subset (by simpa using h)
  have hq : IsPathConnected (Subtype.val '' s) := he.symm ▸ hp
  let _ := isPathConnected_iff_pathConnectedSpace.mp hq
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace

set_option maxHeartbeats 1000000 in
-- Each step restricts to the union with one fewer open disc.
theorem extend {ι : Type*} [PathConnectedSpace Y] {s : Set ι} (hs : s.Finite)
    (i : C(Y, X)) (hi : IsOpenEmbedding i) (x : Y) (f : FundamentalGroup Y x →* G)
    (V : ι → Set X) (ho : ∀ c ∈ s, IsOpen (V c)) (hp : ∀ c ∈ s, IsPathConnected (V c))
    (ht : ∀ c ∈ s, IsPathConnected (range i ∩ V c))
    (hd : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → V c ∩ V d ⊆ range i)
    (hc : ∀ z, z ∈ range i ∨ ∃ c ∈ s, z ∈ V c)
    (hk : ∀ c ∈ s, Kills i f (V c)) :
    PathConnectedSpace X ∧
      ∃ F : FundamentalGroup X (i x) →* G, ∀ a, F (map i x a) = f a := by
  induction s, hs using Set.Finite.induction_on generalizing X with
  | empty =>
    have he : Function.Surjective i := fun z => (hc z).resolve_right (by simp)
    exact ⟨he.pathConnectedSpace i.continuous, map_surj i hi.isEmbedding he x f⟩
  | @insert c s hn _ ih =>
    let A := range i ∪ ⋃ d ∈ s, V d
    have hA : IsOpen A := hi.isOpen_range.union
      (isOpen_biUnion fun d hd' => ho d (Or.inr hd'))
    let j : C(Y, A) := ⟨fun y => ⟨i y, Or.inl ⟨y, rfl⟩⟩, i.continuous.subtype_mk _⟩
    have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j hA.isOpenEmbedding_subtypeVal hi
    have hr (z : A) (h : z.val ∈ range i) : z ∈ range j := by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, Subtype.ext hy⟩
    have hsub (d) (h : d ∈ s) : V d ⊆ A := fun z hz =>
      Or.inr (mem_iUnion₂.mpr ⟨d,h,hz⟩)
    let W (d : ι) := (Subtype.val : A → X) ⁻¹' V d
    obtain ⟨ha, g, hg⟩ := ih j hj W
      (fun d h => (ho d (Or.inr h)).preimage continuous_subtype_val)
      (fun d h => connected_restrict (hsub d h) (hp d (Or.inr h))) (by
        intro d h
        have he : range j ∩ W d = Subtype.val ⁻¹' (range i ∩ V d) := by
          ext z
          exact ⟨fun ⟨⟨y, hy⟩, hz⟩ => ⟨⟨y, congrArg Subtype.val hy⟩, hz⟩,
            fun ⟨hy,hz⟩ => ⟨hr z hy, hz⟩⟩
        rw [he]
        exact connected_restrict (inter_subset_right.trans (hsub d h)) (ht d (Or.inr h)))
      (fun d h e k ne z hz => hr z (hd d (Or.inr h) e (Or.inr k) ne hz))
      (fun z => z.property.imp (hr z) (fun h => by
        obtain ⟨d, hd', hv⟩ := mem_iUnion₂.mp h
        exact ⟨d, hd', hv⟩))
      (fun d h => hk d (Or.inr h))
    have hav : A ∩ V c = range i ∩ V c := by
      refine le_antisymm (fun z hz => ⟨?_, hz.2⟩) (fun z hz => ⟨Or.inl hz.1, hz.2⟩)
      rcases hz.1 with h | h
      · exact h
      obtain ⟨d, hd', ht'⟩ := mem_iUnion₂.mp h
      exact hd d (Or.inr hd') c (Or.inl rfl) (by rintro rfl; contradiction) ⟨ht', hz.2⟩
    have hat : IsPathConnected (A ∩ V c) := hav.symm ▸ ht c (Or.inl rfl)
    have haf := isPathConnected_iff_pathConnectedSpace.mpr ha
    have hv := hp c (Or.inl rfl)
    have hcov : ∀ z, z ∈ A ∨ z ∈ V c := by
      intro z
      rcases hc z with h | ⟨d, rfl | hd', h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      exact Or.inl (hsub d hd' h)
    have htop : A ∪ V c = univ := eq_univ_of_forall hcov
    have hv' := haf.union hv hat.nonempty
    rw [htop] at hv'
    let U : Fin 2 → Set X := Fin.cases A fun _ => V c
    refine ⟨pathConnectedSpace_iff_univ.mpr hv',
      patch U ?_ ?_ ?_ hat j hj.isEmbedding ?_ x f (hk c (Or.inl rfl)) g hg⟩
    · intro k
      fin_cases k
      · exact hA
      exact ho c (Or.inl rfl)
    · intro z _
      exact mem_iUnion.mpr ((hcov z).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩))
    · intro k
      fin_cases k
      · exact haf
      exact hv
    intro z hz
    exact hr z ((show z.val ∈ range i ∩ V c from hav ▸
      (show z.val ∈ A ∩ V c from ⟨z.property,hz⟩)).1)

end WP.V5.GenuineChildCut.TightFill
