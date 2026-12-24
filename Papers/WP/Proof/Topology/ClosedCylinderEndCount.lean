import Papers.WP.Proof.Topology.ClosedCylinderEnds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-! A complete surface with finitely many closed cylindrical ends has
the same number of ends under any homeomorphism. Use the actual cofinal
compact truncations of the given cylinders. -/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace WP.Topology

variable {ι : Type*} {X : Type*} [TopologicalSpace X]
variable {K : Set X} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

private def endPoint (S : ClosedCylinderEnds K A) (i : ι) (p : Ici (0 : ℝ) × A i) :=
  ((S.chart i).symm p).val

private theorem endPoint_embedding (S : ClosedCylinderEnds K A) (i : ι) :
    IsClosedEmbedding (endPoint S i) :=
  (S.closed i).isClosedEmbedding_subtypeVal.comp (S.chart i).symm.isClosedEmbedding

private def endTail (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) : Set X :=
  endPoint S i '' {p | (k : ℝ) < p.1.val}

private def endLow (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) : Set X :=
  endPoint S i '' {p | p.1.val ≤ (k : ℝ)}

private theorem tail_subset_end (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) :
    endTail S k i ⊆ S.ends i := fun _ ⟨p,_,hp⟩ => hp ▸ ((S.chart i).symm p).property

private theorem tail_disjoint_low (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) :
    Disjoint (endTail S k i) (endLow S k i) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have h := (endPoint_embedding S i).injective he
  change (k : ℝ) < p.1.val at hp
  change q.1.val ≤ (k : ℝ) at hq
  rw [← h] at hp
  exact (not_lt_of_ge hq) hp

private theorem tail_disjoint_core (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) :
    Disjoint (endTail S k i) K := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hK
  have hZero := (S.zero_iff i ((S.chart i).symm p)).mp hK
  rw [(S.chart i).apply_symm_apply] at hZero
  change (k : ℝ) < p.1.val at hp
  rw [hZero] at hp
  exact (not_lt_of_ge (Nat.cast_nonneg k)) hp

private theorem endLow_compact [∀ i, CompactSpace (A i)] (S : ClosedCylinderEnds K A)
    (k : ℕ) (i : ι) : IsCompact (endLow S k i) := by
  have hR : IsCompact ({r : Ici (0 : ℝ) | r.val ≤ (k : ℝ)}) := by
    have h := (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) (k : ℝ)))
    exact h.of_isClosed_subset (isClosed_le continuous_subtype_val continuous_const) (fun r hr =>
      ⟨r.property,hr⟩)
  have he : {p : Ici (0 : ℝ) × A i | p.1.val ≤ (k : ℝ)} =
      ({r : Ici (0 : ℝ) | r.val ≤ (k : ℝ)} ×ˢ (univ : Set (A i))) := by
    ext p
    simp only [mem_setOf_eq,mem_prod,mem_univ,and_true]
  unfold endLow
  rw [he]
  exact (hR.prod isCompact_univ).image (endPoint_embedding S i).continuous

private theorem endTail_nonempty [∀ i, Nonempty (A i)] (S : ClosedCylinderEnds K A)
    (k : ℕ) (i : ι) : (endTail S k i).Nonempty := by
  let q : Ici (0 : ℝ) × A i := (⟨(k : ℝ) + 1, (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)⟩,Classical.choice inferInstance)
  exact ⟨endPoint S i q,q,by change (k : ℝ) < (k : ℝ) + 1; linarith,rfl⟩

private theorem endTail_preconnected [∀ i, PreconnectedSpace (A i)] (S : ClosedCylinderEnds K A)
    (k : ℕ) (i : ι) : IsPreconnected (endTail S k i) := by
  have hR : IsPreconnected ({r : Ici (0 : ℝ) | (k : ℝ) < r.val}) := by
    refine IsInducing.subtypeVal.isPreconnected_image.mp ?_
    have he : Subtype.val '' {r : Ici (0 : ℝ) | (k : ℝ) < r.val} = Ioi (k : ℝ) := by
      ext r
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hr
        exact ⟨⟨r,(show (0 : ℝ) ≤ r from (Nat.cast_nonneg k).trans (le_of_lt hr))⟩,hr,rfl⟩
    rw [he]
    exact isPreconnected_Ioi
  have he : {p : Ici (0 : ℝ) × A i | (k : ℝ) < p.1.val} =
      ({r : Ici (0 : ℝ) | (k : ℝ) < r.val} ×ˢ (univ : Set (A i))) := by
    ext p
    simp only [mem_setOf_eq,mem_prod,mem_univ,and_true]
  unfold endTail
  rw [he]
  exact (hR.prod isPreconnected_univ).image _ (endPoint_embedding S i).continuous.continuousOn

private theorem endTail_antitone (S : ClosedCylinderEnds K A) (i : ι) :
    Antitone (fun k => endTail S k i) := by
  intro k l hkl
  apply image_mono
  intro p hp
  change (l : ℝ) < p.1.val at hp
  exact (Nat.cast_le.mpr hkl).trans_lt hp

private theorem endLow_or_tail (S : ClosedCylinderEnds K A) (k : ℕ) (i : ι) {x : X}
    (hx : x ∈ S.ends i) : x ∈ endLow S k i ∨ x ∈ endTail S k i := by
  let p := S.chart i ⟨x,hx⟩
  have hp : endPoint S i p = x := congrArg Subtype.val ((S.chart i).symm_apply_apply ⟨x,hx⟩)
  rcases le_or_gt p.1.val (k : ℝ) with he | he
  · exact Or.inl ⟨p,he,hp⟩
  · exact Or.inr ⟨p,he,hp⟩

private theorem tail_compl_eq [T2Space X] (S : ClosedCylinderEnds K A)
    (k : ℕ) (i : ι) :
    (endTail S k i)ᶜ = (K ∪ endLow S k i) ∪ ⋃ j : {j // j ≠ i}, S.ends j.val := by
  ext x
  constructor
  · intro hx
    have hAll : x ∈ K ∪ ⋃ j, S.ends j := by rw [S.covers]; trivial
    rcases hAll with hK | hE
    · exact Or.inl (Or.inl hK)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hE
      by_cases he : j = i
      · subst j
        exact Or.inl (Or.inr ((endLow_or_tail S k i hj).resolve_right hx))
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  · rintro ((hK | hL) | hE) hT
    · exact disjoint_left.mp (tail_disjoint_core S k i) hT hK
    · exact disjoint_left.mp (tail_disjoint_low S k i) hT hL
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hE
      exact disjoint_left.mp (S.disjoint j.property) hj (tail_subset_end S k i hT)

private theorem endTail_open [T2Space X] [Finite ι] [∀ i, CompactSpace (A i)]
    (S : ClosedCylinderEnds K A) (hK : IsCompact K) (k : ℕ) (i : ι) :
    IsOpen (endTail S k i) := by
  apply isClosed_compl_iff.mp
  rw [tail_compl_eq S k i]
  exact (hK.union (endLow_compact S k i)).isClosed.union
    (isClosed_iUnion_of_finite fun j => S.closed j.val)

private theorem all_tails_compl [Finite ι] [∀ i, CompactSpace (A i)]
    (S : ClosedCylinderEnds K A) (hK : IsCompact K) (k : ℕ) :
    IsCompact ((⋃ i, endTail S k i)ᶜ) := by
  have he : (⋃ i, endTail S k i)ᶜ = K ∪ ⋃ i, endLow S k i := by
    ext x
    constructor
    · intro hx
      have hAll : x ∈ K ∪ ⋃ j, S.ends j := by rw [S.covers]; trivial
      rcases hAll with h | h
      · exact Or.inl h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨j,(endLow_or_tail S k j hj).resolve_right
          (fun ht => hx (mem_iUnion.mpr ⟨j,ht⟩))⟩)
    · rintro (h | h) hx
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact disjoint_left.mp (tail_disjoint_core S k j) hj h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        by_cases e : i = j
        · subst i
          exact disjoint_left.mp (tail_disjoint_low S k j) hj hi
        · have hiE : x ∈ S.ends i := by
            obtain ⟨p,_,hp⟩ := hi
            exact hp ▸ ((S.chart i).symm p).property
          exact disjoint_left.mp (S.disjoint e) hiE (tail_subset_end S k j hj)
  rw [he]
  exact hK.union (isCompact_iUnion fun i => endLow_compact S k i)

private theorem tails_escape_compact [Finite ι] (S : ClosedCylinderEnds K A)
    (D : Set X) (hD : IsCompact D) : ∃ k : ℕ, ∀ i, Disjoint (endTail S k i) D := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  have hEach (i : ι) : ∃ k : ℕ, Disjoint (endTail S k i) D := by
    have h := (endPoint_embedding S i).isCompact_preimage hD
    have hHeight := h.image (continuous_subtype_val.comp continuous_fst)
    obtain ⟨a,ha⟩ := hHeight.bddAbove
    obtain ⟨k,hk⟩ := exists_nat_gt a
    refine ⟨k,disjoint_left.mpr ?_⟩
    rintro _ ⟨p,hp,rfl⟩ hx
    have hr : p.1.val ≤ a := ha ⟨p,hx,rfl⟩
    exact (not_lt_of_ge hr) (hk.trans hp)
  choose M hM using hEach
  refine ⟨Finset.univ.sup M, fun i => (hM i).mono_left ((endTail_antitone S i) ?_)⟩
  exact Finset.le_sup (f := M) (Finset.mem_univ i)

private theorem subset_one_disjoint_open {U : ι → Set X}
    (hOpen : ∀ i, IsOpen (U i)) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (D : Set X) (hD : IsConnected D) (hSub : D ⊆ ⋃ i, U i) :
    ∃ i, D ⊆ U i := by
  obtain ⟨x,hx⟩ := hD.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hSub hx)
  let V := ⋃ j : {j // j ≠ i}, U j.val
  have hCover : D ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hSub hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have hDisV : Disjoint (U i) V := by
    apply disjoint_left.mpr
    intro y hy hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact disjoint_left.mp (hDis j.property) hj hy
  have hOpenV : IsOpen V := isOpen_iUnion fun j : {j // j ≠ i} => hOpen j.val
  exact ⟨i,hD.isPreconnected.subset_left_of_subset_union (hOpen i) hOpenV
    hDisV hCover ⟨x,hx,hi⟩⟩

variable {κ : Type*} {Y : Type*} [TopologicalSpace Y] [T2Space X] [T2Space Y]
variable {L : Set Y} {B : κ → Type*} [∀ j, TopologicalSpace (B j)]
variable [Finite ι] [Finite κ] [∀ i, CompactSpace (A i)] [∀ j, CompactSpace (B j)]
variable [∀ i, ConnectedSpace (A i)] [∀ j, ConnectedSpace (B j)]

private theorem cylinder_end_index_embedding
    (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B)
    (hK : IsCompact K) (hL : IsCompact L) (e : X ≃ₜ Y) : Nonempty (ι ↪ κ) := by
  classical
  let C₀ : Set Y := (⋃ j, endTail T 0 j)ᶜ
  obtain ⟨k,hk⟩ := tails_escape_compact S (e.symm '' C₀)
    ((all_tails_compl T hL 0).image e.symm.continuous)
  have hOne (i : ι) : ∃ j, e '' endTail S k i ⊆ endTail T 0 j := by
    apply subset_one_disjoint_open (endTail_open T hL 0)
      (fun j l hjl => (T.disjoint hjl).mono (tail_subset_end T 0 j) (tail_subset_end T 0 l))
    · exact ⟨(endTail_nonempty S k i).image e,
        (endTail_preconnected S k i).image _ e.continuous.continuousOn⟩
    · rintro _ ⟨x,hx,rfl⟩
      by_contra h
      exact disjoint_left.mp (hk i) hx ⟨e x,h,e.symm_apply_apply x⟩
  choose J hJ using hOne
  let C₁ : Set X := (⋃ i, endTail S k i)ᶜ
  obtain ⟨l,hl⟩ := tails_escape_compact T (e '' C₁)
    ((all_tails_compl S hK k).image e.continuous)
  have hBack (j : κ) : ∃ i, e.symm '' endTail T l j ⊆ endTail S k i := by
    apply subset_one_disjoint_open (endTail_open S hK k)
      (fun i i' hi => (S.disjoint hi).mono (tail_subset_end S k i) (tail_subset_end S k i'))
    · exact ⟨(endTail_nonempty T l j).image e.symm,
        (endTail_preconnected T l j).image _ e.symm.continuous.continuousOn⟩
    · rintro _ ⟨y,hy,rfl⟩
      by_contra h
      exact disjoint_left.mp (hl j) hy ⟨e.symm y,h,e.apply_symm_apply y⟩
  choose I hI using hBack
  let C₂ : Set Y := (⋃ j, endTail T l j)ᶜ
  obtain ⟨k₂,hk₂⟩ := tails_escape_compact S (e.symm '' C₂)
    ((all_tails_compl T hL l).image e.symm.continuous)
  have back (i : ι) : I (J i) = i := by
    obtain ⟨x,hx⟩ := endTail_nonempty S (max k k₂) i
    have hxi := endTail_antitone S i (le_max_left k k₂) hx
    have hx₂ := endTail_antitone S i (le_max_right k k₂) hx
    have hOld := hJ i (mem_image_of_mem e hxi)
    have hHigh : e x ∈ ⋃ j, endTail T l j := by
      by_contra he
      exact disjoint_left.mp (hk₂ i) hx₂ ⟨e x,he,e.symm_apply_apply x⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hHigh
    have hj' : j = J i := by
      by_contra he
      exact disjoint_left.mp (T.disjoint he) (tail_subset_end T l j hj)
        (tail_subset_end T 0 (J i) hOld)
    have hxi' : x ∈ endTail S k (I (J i)) := by
      apply hI (J i)
      exact ⟨e x,hj' ▸ hj,e.symm_apply_apply x⟩
    by_contra he
    exact disjoint_left.mp (S.disjoint he) (tail_subset_end S k _ hxi')
      (tail_subset_end S k i hxi)
  exact ⟨⟨J,fun i i' h => (back i).symm.trans ((congrArg I h).trans (back i'))⟩⟩

/-- A complete homeomorphism preserves the number of genuine closed
cylinder ends of the two compact cores. -/
theorem closedCylinderEnds_card_eq_of_homeomorph
    (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B)
    (hK : IsCompact K) (hL : IsCompact L) (e : X ≃ₜ Y) :
    Nat.card ι = Nat.card κ := by
  obtain ⟨f⟩ := cylinder_end_index_embedding S T hK hL e
  obtain ⟨g⟩ := cylinder_end_index_embedding T S hL hK e.symm
  exact le_antisymm (Nat.card_le_card_of_injective f f.injective)
    (Nat.card_le_card_of_injective g g.injective)

end WP.Topology
