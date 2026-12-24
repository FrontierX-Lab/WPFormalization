import Papers.WP.Proof.Local.GenuineCutModuli.ActualGluedLabelledVertexFibre

/-! The indexed components after cutting exactly one open piece further. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace WP.V5.Stage1.LiteralCutTransplant

universe u
variable {X : Type u} [TopologicalSpace X] {ι κ : Type}

theorem ordered_open_partition_equiv (S : Set X) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (hu : ∀ x, x ∈ S ↔ ∃ i, x ∈ U i) :
    ∃ e : ConnectedComponents S ≃ ι, ∀ (x : S) (i : ι), x.val ∈ U i →
      e (ConnectedComponents.mk x) = i := by
  classical
  let V (i) : Set S := Subtype.val ⁻¹' U i
  have hv (i) : IsOpen (V i) := (ho i).preimage continuous_subtype_val
  have hcl (i) : IsClopen (V i) := by
    refine ⟨?_,hv i⟩
    rw [← isOpen_compl_iff]
    have he : (V i)ᶜ = ⋃ j : {j // j ≠ i}, V j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := (hu x.val).mp x.property
        exact mem_iUnion.mpr ⟨⟨j,fun e => hx (e ▸ hj)⟩,hj⟩
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact fun hi => j.property (hd j.val i x.val hj hi)
    rw [he]
    exact isOpen_iUnion fun j => hv j.val
  have hdis : Pairwise (fun i j => Disjoint (V i) (V j)) := fun i j hij =>
    Set.disjoint_left.mpr fun x hx hy => hij (hd i j x.val hx hy)
  have hun : ⋃ i, V i = univ := Set.eq_univ_of_forall fun x =>
    mem_iUnion.mpr ((hu x.val).mp x.property)
  have hconn (i) : IsConnected (V i) := by
    obtain ⟨x,hx⟩ := (hc i).1
    refine ⟨⟨⟨x,(hu x).mpr ⟨i,hx⟩⟩,hx⟩,?_⟩
    apply IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp
    unfold V
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr
      (show U i ⊆ S from fun x hx => (hu x).mpr ⟨i,hx⟩)]
    exact (hc i).2
  exact ⟨ConnectedComponents.equivOfIsClopenOfIsConnected hcl hdis hun hconn,
    fun x i hx => ConnectedComponents.equivOfIsClopenOfIsConnected_mk hcl hdis hun hconn x hx⟩

theorem replacing_one_piece_components (S : Set X) (U : ι → Set X) (c : ι) (V : κ → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (hvo : ∀ i, IsOpen (V i)) (hvc : ∀ i, IsConnected (V i))
    (hvd : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
    (hv : ∀ x, (x ∈ U c ∧ x ∈ S) ↔ ∃ i, x ∈ V i)
    (hu : ∀ x, x ∈ S → ∃ i, x ∈ U i) (hleaf : ∀ i, i ≠ c → U i ⊆ S) :
    ∃ e : ConnectedComponents S ≃ κ ⊕ {i // i ≠ c},
      (∀ (x : S) i, x.val ∈ V i → e (ConnectedComponents.mk x) = Sum.inl i) ∧
      (∀ (x : S) (i : {i // i ≠ c}), x.val ∈ U i.val →
        e (ConnectedComponents.mk x) = Sum.inr i) := by
  classical
  let W : κ ⊕ {i // i ≠ c} → Set X := Sum.elim V (fun i => U i.val)
  have hW : ∀ x, x ∈ S ↔ ∃ a, x ∈ W a := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hu x hx
      by_cases h : i = c
      · obtain ⟨j,hj⟩ := (hv x).mp ⟨h ▸ hi,hx⟩
        exact ⟨Sum.inl j,hj⟩
      · exact ⟨Sum.inr ⟨i,h⟩,hi⟩
    · rintro ⟨i|j,h⟩
      · exact ((hv x).mpr ⟨i,h⟩).2
      · exact hleaf j.val j.property h
  have hdW : ∀ a b x, x ∈ W a → x ∈ W b → a = b := by
    rintro (i|i) (j|j) x hi hj
    · exact congrArg Sum.inl (hvd i j x hi hj)
    · exact False.elim (j.property (hd j.val c x hj ((hv x).mpr ⟨i,hi⟩).1))
    · exact False.elim (i.property (hd i.val c x hi ((hv x).mpr ⟨j,hj⟩).1))
    · exact congrArg Sum.inr (Subtype.ext (hd i.val j.val x hi hj))
  obtain ⟨e,he⟩ := ordered_open_partition_equiv S W
    (Sum.rec hvo (fun i => ho i.val)) (Sum.rec hvc (fun i => hc i.val)) hdW hW
  exact ⟨e,fun x i => he x (Sum.inl i),fun x i => he x (Sum.inr i)⟩

end WP.V5.Stage1.LiteralCutTransplant
