import Papers.WP.Proof.Geometry.CompactRelativeTwoCell

noncomputable section
open Set Metric _root_.Topology
open scoped Topology
universe u

namespace WP.Topology.SingleTwoCell

variable {X : Type u} [TopologicalSpace X] [T2Space X] (B : Set X) (b : CWComplex B)

/-- The old cells are retained literally, and exactly one new index occurs in dimension 2. -/
def extensionCell (n : ℕ) : Type u := b.cell n ⊕ ULift.{u} (PLift (n = 2))

def extensionMap (χ : (Fin 2 → ℝ) → X) (hb : BijOn χ (ball 0 1) Bᶜ)
    (n : ℕ) (i : extensionCell B b n) : PartialEquiv (Fin n → ℝ) X := by
  cases i with
  | inl i => exact b.map n i
  | inr i =>
    have hn := i.down.down
    subst n
    exact hb.toPartialEquiv χ (ball 0 1) Bᶜ

omit [T2Space X] in
theorem old_closedCell_subset (n : ℕ) (i : b.cell n) :
    b.map n i '' closedBall 0 1 ⊆ B := by
  intro x hx
  have hu : x ∈ ⋃ m, ⋃ j : b.cell m, b.map m j '' closedBall 0 1 :=
    mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, hx⟩⟩
  exact b.union' ▸ hu

variable (hfinite : ∀ n : ℕ, Finite (b.cell n))
    (hdim : ∀ n : ℕ, 2 ≤ n → IsEmpty (b.cell n))
    (χ : (Fin 2 → ℝ) → X) (hc : ContinuousOn χ (closedBall 0 1))
    (hb : BijOn χ (ball 0 1) Bᶜ) (hs : MapsTo χ (sphere 0 1) B)
    (hcover : χ '' closedBall 0 1 = univ)

/-- A finite one-dimensional CW base and one genuine disk characteristic map give
an absolute finite CW structure on the SAME ambient space. -/
@[instance_reducible]
def extendOneTwoCell : CWComplex (univ : Set X) := by
  classical
  have hfin (n : ℕ) : Finite (extensionCell B b n) := by
    let : Finite (b.cell n) := hfinite n
    unfold extensionCell
    infer_instance
  have hempty : ∀ᶠ n in Filter.atTop, IsEmpty (extensionCell B b n) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    refine ⟨fun i => ?_⟩
    cases i with
    | inl i => exact (hdim n (by omega)).false i
    | inr i => have hi := i.down.down; omega
  apply CWComplex.mkFinite univ (extensionCell B b) (extensionMap B b χ hb) hempty hfin
  · intro n i
    cases i with
    | inl i => exact b.source_eq n i
    | inr i => have hn := i.down.down; subst n; rfl
  · intro n i
    cases i with
    | inl i => exact b.continuousOn n i
    | inr i => have hn := i.down.down; subst n; exact hc
  · intro n i
    cases i with
    | inl i => exact b.continuousOn_symm n i
    | inr i =>
      have hn := i.down.down
      subst n
      exact WP.Topology.RelativeTwoCell.continuousOn_disk_open_inverse B χ hc hb hs
  · rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change Disjoint (b.map n i '' ball 0 1) (b.map m j '' ball 0 1)
        apply b.pairwiseDisjoint' (mem_univ ⟨n, i⟩) (mem_univ ⟨m, j⟩)
        intro he
        exact hne (congrArg (fun p : Σ k, b.cell k =>
          (⟨p.1, Sum.inl p.2⟩ : Σ k, extensionCell B b k)) he)
      | inr j =>
        have hm := j.down.down
        subst m
        change Disjoint (b.map n i '' ball 0 1) (χ '' ball 0 1)
        rw [hb.image_eq]
        exact disjoint_of_subset_left
          ((image_mono ball_subset_closedBall).trans (old_closedCell_subset B b n i))
          disjoint_compl_right
    | inr i =>
      have hn := i.down.down
      subst n
      cases j with
      | inl j =>
        change Disjoint (χ '' ball 0 1) (b.map m j '' ball 0 1)
        rw [hb.image_eq]
        exact (disjoint_of_subset_left
          ((image_mono ball_subset_closedBall).trans (old_closedCell_subset B b m j))
          disjoint_compl_right).symm
      | inr j =>
        have hm := j.down.down
        subst m
        have hij : i = j := Subsingleton.elim _ _
        subst j
        exact (hne rfl).elim
  · intro n i
    cases i with
    | inl i =>
      obtain ⟨I, hI⟩ := b.mapsTo' n i
      intro x hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hI hx)
      obtain ⟨hmn, hm⟩ := mem_iUnion.mp hm
      obtain ⟨j, hj⟩ := mem_iUnion.mp hm
      obtain ⟨_hji, hj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn,
        mem_iUnion.mpr ⟨Sum.inl j, hj⟩⟩⟩
    | inr i =>
      have hn := i.down.down
      subst n
      intro x hx
      have hB := hs hx
      rw [← b.union'] at hB
      obtain ⟨m, hm⟩ := mem_iUnion.mp hB
      obtain ⟨j, hj⟩ := mem_iUnion.mp hm
      have hlt : m < 2 := by
        by_contra hh
        exact (hdim m (by omega)).false j
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hlt,
        mem_iUnion.mpr ⟨Sum.inl j, hj⟩⟩⟩
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ χ '' closedBall 0 1 := by rw [hcover]; exact mem_univ x
    exact mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨Sum.inr ⟨⟨rfl⟩⟩, hx⟩⟩

theorem extendOneTwoCell_finite :
    @RelCWComplex.Finite X _ univ ∅
      (@CWComplex.instRelCWComplex X _ univ
        (extendOneTwoCell B b hfinite hdim χ hc hb hs hcover)) := by
  let : CWComplex (univ : Set X) := extendOneTwoCell B b hfinite hdim χ hc hb hs hcover
  refine { eventually_isEmpty_cell := ?_, finite_cell := ?_ }
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    change IsEmpty (extensionCell B b n)
    refine ⟨fun i => ?_⟩
    cases i with
    | inl i => exact (hdim n (by omega)).false i
    | inr i => have hi := i.down.down; omega
  · intro n
    change Finite (extensionCell B b n)
    let : Finite (b.cell n) := hfinite n
    unfold extensionCell
    infer_instance

/-- The old maps, including their values outside the parameter ball, are unchanged. -/
theorem extendOneTwoCell_old_map (n : ℕ) (i : b.cell n) (x : Fin n → ℝ) :
    (extendOneTwoCell B b hfinite hdim χ hc hb hs hcover).map n (Sum.inl i) x =
      b.map n i x := rfl

/-- In every dimension other than 2, the retained indices are exactly all indices. -/
def extendOneTwoCell_lowEquiv (n : ℕ) (hn : n ≠ 2) : b.cell n ≃
    (extendOneTwoCell B b hfinite hdim χ hc hb hs hcover).cell n := by
  let : IsEmpty (ULift.{u} (PLift (n = 2))) := ⟨fun i => hn i.down.down⟩
  exact (Equiv.sumEmpty _ _).symm

@[simp] theorem extendOneTwoCell_lowEquiv_apply (n : ℕ) (hn : n ≠ 2) (i : b.cell n) :
    extendOneTwoCell_lowEquiv B b hfinite hdim χ hc hb hs hcover n hn i = Sum.inl i := rfl

theorem extendOneTwoCell_new_map (x : Fin 2 → ℝ) :
    (extendOneTwoCell B b hfinite hdim χ hc hb hs hcover).map 2
      (Sum.inr ⟨⟨rfl⟩⟩) x = χ x := rfl

theorem extendOneTwoCell_card (n : ℕ) :
    Nat.card ((extendOneTwoCell B b hfinite hdim χ hc hb hs hcover).cell n) =
      Nat.card (b.cell n) + if n = 2 then 1 else 0 := by
  let : Finite (b.cell n) := hfinite n
  change Nat.card (b.cell n ⊕ ULift (PLift (n = 2))) = _
  rw [Nat.card_sum]
  by_cases hn : n = 2
  · simp [hn]
  · have : IsEmpty (ULift.{u} (PLift (n = 2))) := ⟨fun i => hn i.down.down⟩
    simp [hn]

theorem extendOneTwoCell_no_higher (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty ((extendOneTwoCell B b hfinite hdim χ hc hb hs hcover).cell n) := by
  change IsEmpty (extensionCell B b n)
  refine ⟨fun i => ?_⟩
  cases i with
  | inl i => exact (hdim n (by omega)).false i
  | inr i => have hi := i.down.down; omega

end WP.Topology.SingleTwoCell
