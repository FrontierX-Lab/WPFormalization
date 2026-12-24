import Papers.WP.Proof.Combinatorics.ProfileNonleading.Matching
import Papers.WP.Proof.Critical.CutRealizationTransport
import Papers.WP.Proof.Local.CutEdgeReindex.Objects

/-! The original leading designation is intrinsic to the genuine two-root
cut. Cusp labels, vertex enumerations and half-edge flips do not change it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Stage1
open WP.External WP.Critical CarrierCut CutClassified ProfileCover ProfileNonleading
open scoped Classical BigOperators
variable {n r q : ℕ}

/-- The source test in Proposition W.4, on the actual distinguished
components of a cut. The exterior tests use their original positive slot
degrees, before the parent cusp labels are distributed. -/
def cutAllocationLeading (D : MulticurveCutData n r)
    (U : Finset (Fin D.components)) : Prop :=
  (∑ i ∈ U, D.genus i) = 0 ∧ (degreeTwoCaps D U).card = 0 ∧
    (stableVertices D U).card = 1 ∧ (D.internalEdges U).card = 0 ∧
    carrierSlots D U = (degreeOneCaps D U).card + U.card

/-- The same original cut statistics with a specified carrier-slot offset.
An exterior marked waist contributes two exterior half-sides, so the
single-carrier mixed profile uses offset zero. -/
def cutAllocationLeadingWithOffset (D : MulticurveCutData n r)
    (U : Finset (Fin D.components)) (offset : ℕ) : Prop :=
  (∑ i ∈ U, D.genus i) = 0 ∧ (degreeTwoCaps D U).card = 0 ∧
    (stableVertices D U).card = 1 ∧ (D.internalEdges U).card = 0 ∧
    carrierSlots D U = (degreeOneCaps D U).card + offset

/-- The genuine actual test is the very predicate used by the existing
quantitative nonleading estimate on the same numerical labels. -/
theorem cutAllocationLeading_cutData (S : CutSkeleton r q)
    (U : Finset (Fin q)) (h a : Fin q → ℕ) (σ : Fin n → Fin q)
    (hU : ∀ i ∈ U, a i = h i) :
    cutAllocationLeading (S.cutData a σ) U ↔ OriginalLeading S U h a := by
  have hSum : (∑ i ∈ U, a i) = ∑ i ∈ U, h i := Finset.sum_congr rfl hU
  unfold cutAllocationLeading OriginalLeading
  change ((∑ i ∈ U, a i) = 0 ∧ _) ↔ _
  rw [hSum]
  rfl

private theorem genusSlot_filter_card_transport {s : ℕ} {D : MulticurveCutData n r}
    {E : MulticurveCutData n s} (e : Fin D.components ≃ Fin E.components)
    (hGenus : ∀ v, D.genus v = E.genus (e v))
    (hSlot : ∀ v, slotCount D v = slotCount E (e v))
    (U : Finset (Fin D.components)) (C : ℕ → ℕ → Prop) :
    ((outsideVertices D U).filter (fun v => C (D.genus v) (slotCount D v))).card =
      ((outsideVertices E (U.map e.toEmbedding)).filter
        (fun v => C (E.genus v) (slotCount E v))).card := by
  have he :
      ((outsideVertices D U).filter (fun v => C (D.genus v) (slotCount D v))).map
        e.toEmbedding =
      (outsideVertices E (U.map e.toEmbedding)).filter
        (fun v => C (E.genus v) (slotCount E v)) := by
    ext v
    obtain ⟨x,rfl⟩ := e.surjective v
    simp only [outsideVertices, Finset.mem_map_equiv, Equiv.symm_apply_apply,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, ← hGenus x, ← hSlot x]
  rw [← he,Finset.card_map]

/-- The original leading designation depends on the actual genera, each
individual half-side count, and the number of internal edges. -/
theorem cutAllocationLeadingWithOffset_transport {s : ℕ} {D : MulticurveCutData n r}
    {E : MulticurveCutData n s} (e : Fin D.components ≃ Fin E.components)
    (hGenus : ∀ v, D.genus v = E.genus (e v))
    (hSlot : ∀ v, slotCount D v = slotCount E (e v))
    (U : Finset (Fin D.components)) (offset : ℕ)
    (hInt : (D.internalEdges U).card = (E.internalEdges (U.map e.toEmbedding)).card) :
    cutAllocationLeadingWithOffset D U offset ↔ cutAllocationLeadingWithOffset E (U.map e.toEmbedding) offset := by
  let V := U.map e.toEmbedding
  have hOne : (degreeOneCaps D U).card = (degreeOneCaps E V).card := by
    convert genusSlot_filter_card_transport e hGenus hSlot U (fun g k => g = 0 ∧ k = 1) using 2 <;>
      simp [degreeOneCaps, V] <;> ext v <;> simp
  have hTwo : (degreeTwoCaps D U).card = (degreeTwoCaps E V).card := by
    convert genusSlot_filter_card_transport e hGenus hSlot U (fun g k => g = 0 ∧ k = 2) using 2 <;>
      simp [degreeTwoCaps, V] <;> ext v <;> simp
  have hStable : (stableVertices D U).card = (stableVertices E V).card := by
    convert genusSlot_filter_card_transport e hGenus hSlot U WP.Stable using 2 <;> simp [stableVertices, V] <;> ext v <;> simp
  have hGen : (∑ i ∈ U, D.genus i) = ∑ i ∈ V, E.genus i := by
    unfold V
    rw [Finset.sum_map]
    simp only [Equiv.toEmbedding_apply,hGenus]
  have hCarrier : carrierSlots D U = carrierSlots E V := by
    rw [carrierSlots_eq_sum,carrierSlots_eq_sum]
    unfold V
    rw [Finset.sum_map]
    simp only [Equiv.toEmbedding_apply,hSlot]
  unfold cutAllocationLeadingWithOffset
  rw [hGen,hOne,hTwo,hStable,hCarrier,hInt]

theorem cutAllocationLeading_transport {s : ℕ} {D : MulticurveCutData n r}
    {E : MulticurveCutData n s} (e : Fin D.components ≃ Fin E.components)
    (hGenus : ∀ v, D.genus v = E.genus (e v))
    (hSlot : ∀ v, slotCount D v = slotCount E (e v))
    (U : Finset (Fin D.components))
    (hInt : (D.internalEdges U).card = (E.internalEdges (U.map e.toEmbedding)).card) :
    cutAllocationLeading D U ↔ cutAllocationLeading E (U.map e.toEmbedding) := by
  have he := cutAllocationLeadingWithOffset_transport e hGenus hSlot U U.card hInt
  change cutAllocationLeadingWithOffset D U U.card ↔
    cutAllocationLeadingWithOffset E (U.map e.toEmbedding) (U.map e.toEmbedding).card
  simpa only [Finset.card_map] using he

/-- The original leading predicate is invariant under the genuine cut
isomorphism. In particular the nonleading indicator may be transported
together with the two rooted WP fibre factors. -/
theorem cutAllocationLeadingWithOffset_isomorphism {D E : MulticurveCutData n r}
    (e : D.Isomorphism E) (U : Finset (Fin D.components)) (offset : ℕ) :
    cutAllocationLeadingWithOffset D U offset ↔ cutAllocationLeadingWithOffset E (U.map e.vertexEquiv.toEmbedding) offset := by
  let V := U.map e.vertexEquiv.toEmbedding
  have hSlot (v : Fin D.components) : slotCount D v = slotCount E (e.vertexEquiv v) := by
    simpa only [CutGraphData.degree, slotCount, Fintype.card_subtype] using e.degree_eq v
  have hInt : D.internalEdges U = E.internalEdges V := by
    ext d
    have hedge (i : Fin 2) : D.edgeVertex (d,i) ∈ U ↔
        E.edgeVertex (d,if e.flip d then i.rev else i) ∈ V := by
      rw [← e.edge_eq d i]
      simp [V]
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    have h0 := hedge 0
    have h1 := hedge 1
    cases h₂ : e.flip d
    · simp only [h₂,Bool.false_eq_true,ite_false] at h0 h1
      exact and_congr h0 h1
    · simp only [h₂,ite_true] at h0 h1
      have hz : (0 : Fin 2).rev = 1 := by decide
      have ho : (1 : Fin 2).rev = 0 := by decide
      rw [hz] at h0
      rw [ho] at h1
      exact (and_congr h0 h1).trans and_comm
  exact cutAllocationLeadingWithOffset_transport e.vertexEquiv (fun v => (e.genus_eq v).symm) hSlot U offset
    (congrArg Finset.card hInt)

theorem cutAllocationLeading_isomorphism {D E : MulticurveCutData n r}
    (e : D.Isomorphism E) (U : Finset (Fin D.components)) :
    cutAllocationLeading D U ↔ cutAllocationLeading E (U.map e.vertexEquiv.toEmbedding) := by
  have he := cutAllocationLeadingWithOffset_isomorphism e U U.card
  change cutAllocationLeadingWithOffset D U U.card ↔
    cutAllocationLeadingWithOffset E (U.map e.vertexEquiv.toEmbedding) (U.map e.vertexEquiv.toEmbedding).card
  simpa only [Finset.card_map] using he

/-- Ordered roots transport the leading designation together with their slots. -/
theorem cutAllocationLeading_ordered_isomorphism {D E : MulticurveCutData n r}
    (e : D.Isomorphism E) (roots : Fin 2 → Fin D.components) :
    cutAllocationLeading D {roots 0, roots 1} ↔
      cutAllocationLeading E {e.vertexEquiv (roots 0), e.vertexEquiv (roots 1)} := by
  simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] using
    cutAllocationLeading_isomorphism e {roots 0, roots 1}

/-- For a cover by rooted pieces, the rank and all half-side counts already
fix the number of internal edges. This version applies to geometric change
of edge enumeration, where individual half-side indices need not agree. -/
theorem cutAllocationLeading_of_edge_cover {s : ℕ} {D : MulticurveCutData n r}
    {E : MulticurveCutData n s} (e : Fin D.components ≃ Fin E.components)
    (hGenus : ∀ v, D.genus v = E.genus (e v))
    (hSlot : ∀ v, slotCount D v = slotCount E (e v))
    (U : Finset (Fin D.components))
    (hD : ∀ a : Fin r, D.edgeVertex (a, 0) ∈ U ∨ D.edgeVertex (a, 1) ∈ U)
    (hE : ∀ a : Fin s, E.edgeVertex (a, 0) ∈ U.map e.toEmbedding ∨
      E.edgeVertex (a, 1) ∈ U.map e.toEmbedding) :
    cutAllocationLeading D U ↔ cutAllocationLeading E (U.map e.toEmbedding) := by
  have hRank : r = s := by
    have hSum : (∑ v, slotCount D v) = ∑ v, slotCount E v :=
      (Finset.sum_congr rfl (fun v _ => hSlot v)).trans (e.sum_comp (slotCount E))
    rw [sum_slots, sum_slots] at hSum
    omega
  have hCarrier : carrierSlots D U = carrierSlots E (U.map e.toEmbedding) := by
    rw [carrierSlots_eq_sum, carrierSlots_eq_sum, Finset.sum_map]
    exact Finset.sum_congr rfl (fun v _ => hSlot v)
  have hEdgesD := carrierSlots_eq_edges_add_internal D U hD
  have hEdgesE := carrierSlots_eq_edges_add_internal E (U.map e.toEmbedding) hE
  apply cutAllocationLeading_transport e hGenus hSlot U
  omega

/-- A physical change of edge labels leaves the numerical classification
unchanged, before the actual length coordinates are integrated. -/
theorem cutAllocationLeading_edgePullback {s : ℕ} (D : MulticurveCutData n r)
    (e : Fin s ≃ Fin r) (U : Finset (Fin D.components)) :
    cutAllocationLeading (CutEdgeReindex.edgePullback D e) U ↔ cutAllocationLeading D U := by
  let E := CutEdgeReindex.edgePullback D e
  have hSlot (v : Fin D.components) : slotCount E v = slotCount D v := by
    have he := Fintype.card_congr ((CutEdgeReindex.halfSideEquiv e).subtypeEquiv
      (p := fun a => E.edgeVertex a = v) (q := fun a => D.edgeVertex a = v) (fun _ => Iff.rfl))
    simpa only [slotCount, Fintype.card_subtype] using he
  have hInt : (E.internalEdges U).card = (D.internalEdges U).card := by
    have he := Fintype.card_congr (e.subtypeEquiv
      (p := fun a => E.edgeVertex (a, 0) ∈ U ∧ E.edgeVertex (a, 1) ∈ U)
      (q := fun a => D.edgeVertex (a, 0) ∈ U ∧ D.edgeVertex (a, 1) ∈ U) (fun _ => Iff.rfl))
    simpa only [MulticurveCutData.internalEdges, Fintype.card_subtype] using he
  simpa only [Equiv.refl_toEmbedding, Finset.map_refl] using
    cutAllocationLeading_transport (D := E) (E := D) (Equiv.refl _) (fun _ => rfl) hSlot U
      (by simpa only [Equiv.refl_toEmbedding, Finset.map_refl] using hInt)

end WP.V5.Stage1
