import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLocalLabelSymmetry
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularBlackRank
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalFiniteLabelIdentification

/-! The actual outgoing-order label law at a black degree is the symmetric
law obtained by forgetting the original red mark and physical slot. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common MeasureTheory Set Function VertexRoot CyclicReroot CutRootComparison RedSlots
open WP.V5.Brownian.BC.Geometry

/-- A black slot is shifted by one physical rank exactly when the red leaf
lies no later than the requested position. -/
def ordinaryAngularPhysicalRank (p : PatchShape) (i : ℕ) : ℕ :=
  i + (angularRedRank p).elim 0 (fun t => if t ≤ i then 1 else 0)

def ordinaryAngularOutgoingLabel (i : ℕ) (d : RootBlobSeed) : ℝ :=
  angularLabelAtRank (ordinaryAngularPhysicalRank d.1 i) d

theorem measurable_ordinaryAngularOutgoingLabel (i : ℕ) :
    Measurable (ordinaryAngularOutgoingLabel i) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (measurable_angularLabelAtRank (ordinaryAngularPhysicalRank p i)).comp
    (WP.V5.BC.measurable_sigma_inclusion p)

private theorem angularBlackPortSlice_iff (N K r i : ℕ)
    (hi : 0 < i) (d : RootBlobSeed) :
    d ∈ angularBlackPortSlice N K r i ↔
      d.1.shape.numLeaves = N ∧ blackPorts d.1 = K ∧ angularRedRank d.1 ≠ some 0 ∧
        ordinaryAngularPhysicalRank d.1 i = r := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  unfold ordinaryAngularPhysicalRank redBeforeRank
  cases h : angularRedRank d.1 with
  | none => simp [eq_comm]
  | some t =>
    simp only [Option.elim]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ht => ?_
    have ht' : t ≠ 0 := fun h => ht (congrArg some h)
    simp only [ne_eq, Option.some.injEq]
    split_ifs <;> omega

private theorem ordinaryAngularPhysicalRank_in_range (K i : ℕ) (d : RootBlobSeed)
    (hd : blackPorts d.1 = K) (hi : 0 < i) (hKi : i < K) :
    0 < ordinaryAngularPhysicalRank d.1 i ∧
      ordinaryAngularPhysicalRank d.1 i ≤ d.1.shape.numLeaves := by
  have h := blackPorts_redBit d.1
  rw [VertexRoot.totalDegree, leafIndex_card, hd] at h
  unfold ordinaryAngularPhysicalRank angularRedRank
  unfold redBit at h
  cases hh : d.1.redLeaf with
  | none =>
    simp only [Option.map_none, Option.elim, Nat.add_zero]
    simp only [hh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
    omega
  | some r =>
    simp only [Option.map_some, Option.elim]
    simp only [hh, Option.isSome_some, ↓reduceIte] at h
    split <;> omega

private theorem angularRedRank_eq_zero (p : PatchShape) :
    angularRedRank p = some 0 ↔ RootPortRed p := by
  unfold angularRedRank RootPortRed
  cases hp : p.redLeaf with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h
      exact (leafOrder p.shape).injective
        (Fin.ext (h.trans (leafOrder_incoming p.shape).symm))
    · rintro rfl
      exact leafOrder_incoming p.shape

def ordinaryAngularDegreeSet (K : ℕ) : Set RootBlobSeed :=
  {d | blackPorts d.1 = K ∧ ¬RootPortRed d.1}

private def ordinaryAngularDegreeSlices (K i : ℕ) (a : ℕ × ℕ) : Set RootBlobSeed :=
  if 0 < a.2 ∧ a.2 ≤ a.1 then angularBlackPortSlice a.1 K a.2 i else ∅

private theorem ordinaryAngularDegreeSlices_measurable (K i : ℕ) (a : ℕ × ℕ) :
    MeasurableSet (ordinaryAngularDegreeSlices K i a) := by
  unfold ordinaryAngularDegreeSlices
  split
  · exact measurableSet_angularBlackPortSlice _ _ _ _
  · exact MeasurableSet.empty

private theorem ordinaryAngularDegreeSlices_mem (K i : ℕ) (a : ℕ × ℕ) (d : RootBlobSeed)
    (hi : 0 < i) (hKi : i < K) :
    d ∈ ordinaryAngularDegreeSlices K i a ↔
      d ∈ ordinaryAngularDegreeSet K ∧
        (d.1.shape.numLeaves, ordinaryAngularPhysicalRank d.1 i) = a := by
  unfold ordinaryAngularDegreeSlices
  rcases a with ⟨N,r⟩
  by_cases h : 0 < r ∧ r ≤ N
  · rw [ite_eq_left h, angularBlackPortSlice_iff N K r i hi d]
    simp only [ordinaryAngularDegreeSet, mem_ofPred_eq, Prod.mk.injEq,
      show (angularRedRank d.1 ≠ some 0) = (¬ RootPortRed d.1) from
        propext (not_congr (angularRedRank_eq_zero d.1))]
    tauto
  · simp only [h, ↓reduceIte, notMem_empty, false_iff]
    rintro ⟨⟨hK,_⟩,he⟩
    have hR := ordinaryAngularPhysicalRank_in_range K i d hK hi hKi
    have h₁ : d.1.shape.numLeaves = N := congrArg Prod.fst he
    have h₂ : ordinaryAngularPhysicalRank d.1 i = r := congrArg Prod.snd he
    exact h ⟨by omega,by omega⟩

private theorem ordinaryAngularDegreeSlices_pairwise (K i : ℕ) (hi : 0 < i) (hKi : i < K) :
    Pairwise (Disjoint on ordinaryAngularDegreeSlices K i) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro d ha hb
  rw [ordinaryAngularDegreeSlices_mem K i a d hi hKi] at ha
  rw [ordinaryAngularDegreeSlices_mem K i b d hi hKi] at hb
  exact hab (ha.2.symm.trans hb.2)

private theorem ordinaryAngularDegreeSlices_iUnion (K i : ℕ) (hi : 0 < i) (hKi : i < K) :
    (⋃ a, ordinaryAngularDegreeSlices K i a) = ordinaryAngularDegreeSet K := by
  ext d
  simp only [mem_iUnion, ordinaryAngularDegreeSlices_mem K i _ d hi hKi, exists_and_left,
    exists_eq', and_true]

private theorem angularBlackOutgoingLabelMeasure_eq_degree (K i : ℕ) (hi : 0 < i) (hKi : i < K) :
    angularBlackOutgoingLabelMeasure K i =
      (rootPatchMeasure.restrict (ordinaryAngularDegreeSet K)).map
      (ordinaryAngularOutgoingLabel i) := by
  rw [← ordinaryAngularDegreeSlices_iUnion K i hi hKi,
    Measure.restrict_iUnion (ordinaryAngularDegreeSlices_pairwise K i hi hKi)
      (ordinaryAngularDegreeSlices_measurable K i),
    Measure.map_sum (measurable_ordinaryAngularOutgoingLabel i).aemeasurable]
  unfold angularBlackOutgoingLabelMeasure
  apply congrArg Measure.sum
  funext a
  by_cases h : 0 < a.2 ∧ a.2 ≤ a.1
  · simp only [ordinaryAngularDegreeSlices, h]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (measurableSet_angularBlackPortSlice a.1 K a.2 i)]
      with d hd
    have he := (angularBlackPortSlice_iff a.1 K a.2 i hi d).mp hd
    change angularLabelAtRank a.2 d = angularLabelAtRank (ordinaryAngularPhysicalRank d.1 i) d
    rw [he.2.2.2]
  · simp only [ordinaryAngularDegreeSlices, h, ↓reduceIte, Measure.restrict_empty, Measure.map_zero]

/-- Under the exact native root-patch law restricted only by its black degree,
the genuine ordered outgoing displacement is symmetric. -/
theorem ordinaryAngularOutgoingLabel_degree_symmetric (K i : ℕ) (hi : 0 < i) (hKi : i < K) :
    let μ := (rootPatchMeasure.restrict (ordinaryAngularDegreeSet K)).map
      (ordinaryAngularOutgoingLabel i)
    μ.map (fun x : ℝ => -x) = μ := by
  dsimp only
  rw [← angularBlackOutgoingLabelMeasure_eq_degree K i hi hKi]
  exact angularBlackOutgoingLabelMeasure_symmetric K i

private theorem ordinaryAngularPhysicalRank_of_black (s : Shape) (red : Option (LeafNodeIndex s))
    (j : LeafNodeIndex s) (hj : red ≠ some j) (i : ℕ)
    (h : i = (leafNodeOrder s j).val + 1 -
      red.elim 0 (fun k => if (leafNodeOrder s k).val < (leafNodeOrder s j).val then 1 else 0)) :
    ordinaryAngularPhysicalRank (ordinaryRootTagPatch ⟨s,red⟩) i =
      (leafNodeOrder s j).val + 1 := by
  unfold ordinaryAngularPhysicalRank angularRedRank ordinaryRootTagPatch
  cases red with
  | none => simpa using h
  | some k =>
    have hne : (leafNodeOrder s k).val ≠ (leafNodeOrder s j).val := by
      intro he
      exact hj (congrArg some ((leafNodeOrder s).injective (Fin.ext he)))
    simp only [Option.map_some, Option.elim, leafOrder_nonroot_val] at h ⊢
    by_cases hk : (leafNodeOrder s k).val < (leafNodeOrder s j).val
    · simp only [hk, ↓reduceIte] at h
      split <;> omega
    · simp only [hk, ↓reduceIte] at h
      split <;> omega

/-- At a genuine ordered offspring slot, the readout agrees with the original
finite child's angular trace. -/
theorem ordinaryAngularOutgoingLabel_eq_originalChild (r : OrdinaryRootForest)
    (i : Fin (ordinaryRootBlackOrder r.1).length) :
    ordinaryAngularOutgoingLabel (i.val + 1) (ordinaryRootPatchReadout r) =
      actualBlackMutantPhysicalLabelIncrement
        (actualOrdinaryMarkedPhysicalChild r (ordinaryRootBlackOrderEquiv r.1 i)) := by
  let p := ordinaryRootTagPatch r.1
  let j := ordinaryRootBlackOrderEquiv r.1 i
  let n := (leafNodeOrder r.1.1 j.val).val
  let t := ordinaryAngularPhysicalRank p (i.val + 1)
  have hn := ordinaryRootBlackOrderEquiv_rank r.1 i
  dsimp only at hn
  change i.val + 1 = n + 1 - r.1.2.elim 0
    (fun k => if (leafNodeOrder r.1.1 k).val < n then 1 else 0) at hn
  have ht : t = n + 1 :=
    ordinaryAngularPhysicalRank_of_black r.1.1 r.1.2 j.val j.property (i.val + 1) hn
  have htN : t ≤ p.shape.numLeaves := by
    rw [ht]
    exact (leafNodeOrder r.1.1 j.val).isLt
  have hport : angularLeafAtRank p.shape t = Sum.inr j.val := by
    apply (leafOrder p.shape).injective
    apply Fin.ext
    rw [angularLeafAtRank_rank p.shape t htN,ht,leafOrder_nonroot_val]
    change n + 1 = 1 + n
    omega
  rw [actualBlackMutantPhysicalLabelIncrement_eq_angularLeafLabel]
  change angularLeafLabel p.shape r.2.1 (angularLeafAtRank p.shape t) =
    angularLeafLabel p.shape r.2.1 (ordinaryRootOutgoingBlackPortEquiv r.1 j).val.val
  rw [hport, ordinaryRootOutgoingBlackPortEquiv_apply_val]

/-- The actual ordinary root patch disintegration gives the symmetric
outgoing root label on the original critical finite tree. -/
theorem ordinaryCriticalHalf_orderedAngularLabel_symmetric (K i : ℕ)
    (hi : 0 < i) (hKi : i < K) :
    let root := ordinaryRootPatchReadout ∘ ordinaryRootReadout
    let labelLaw := ((criticalTreeMeasure (Real.pi / 2)).restrict
      (root ⁻¹' ordinaryAngularDegreeSet K)).map (ordinaryAngularOutgoingLabel i ∘ root)
    labelLaw.map (fun x : ℝ => -x) = labelLaw := by
  dsimp only
  let root := ordinaryRootPatchReadout ∘ ordinaryRootReadout
  let S := ordinaryAngularDegreeSet K
  have hroot : Measurable root :=
    measurable_ordinaryRootPatchReadout.comp measurable_ordinaryRootReadout
  have hS : MeasurableSet S := measurableSet_shapeEvent fun p => blackPorts p = K ∧ ¬RootPortRed p
  have hsub : S ⊆ cutRootSeedSet := fun _ hd => hd.2
  have he : ((criticalTreeMeasure (Real.pi / 2)).restrict (root ⁻¹' S)).map
      (ordinaryAngularOutgoingLabel i ∘ root) =
      (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel i) := by
    rw [← Measure.map_map (measurable_ordinaryAngularOutgoingLabel i) hroot,
      ← Measure.restrict_map hroot hS]
    rw [show (criticalTreeMeasure (Real.pi / 2)).map root = cutRootMeasure from
      ordinaryCriticalHalf_map_rootPatch]
    unfold cutRootMeasure
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.mpr hsub]
  rw [he]
  exact ordinaryAngularOutgoingLabel_degree_symmetric K i hi hKi


/-- The exact outgoing slot at fixed black degree is sign-symmetric
even after also fixing the original red decoration bit. -/
theorem ordinaryAngularOutgoingLabel_degree_redBit_symmetric (K i b : ℕ)
    (hi : 0 < i) (hKi : i < K) :
    let S := ordinaryAngularDegreeSet K ∩ {d : RootBlobSeed | redBit d.1 = b}
    let μ := (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel i)
    μ.map (fun x : ℝ => -x) = μ := by
  intro S μ
  let B := {d : RootBlobSeed | redBit d.1 = b}
  let U (p : ℕ × ℕ) := ordinaryAngularDegreeSlices K i p ∩ B
  have hB : MeasurableSet B := measurableSet_shapeEvent fun p => redBit p = b
  have hM (p : ℕ × ℕ) : MeasurableSet (U p) :=
    (ordinaryAngularDegreeSlices_measurable K i p).inter hB
  have hP : Pairwise (Disjoint on U) := by
    intro x y hxy
    exact (ordinaryAngularDegreeSlices_pairwise K i hi hKi hxy).mono
      inter_subset_left inter_subset_left
  have hSet : (⋃ p, U p) = S := by
    change (⋃ p, ordinaryAngularDegreeSlices K i p ∩ B) = ordinaryAngularDegreeSet K ∩ B
    rw [← iUnion_inter,ordinaryAngularDegreeSlices_iUnion K i hi hKi]
  let f := ordinaryAngularOutgoingLabel i
  have hf : Measurable f := measurable_ordinaryAngularOutgoingLabel i
  have hLaw : μ = Measure.sum (fun p : ℕ × ℕ => (rootPatchMeasure.restrict (U p)).map f) := by
    change (rootPatchMeasure.restrict S).map f = _
    rw [← hSet,Measure.restrict_iUnion hP hM,Measure.map_sum hf.aemeasurable]
  rw [hLaw,Measure.map_sum measurable_neg.aemeasurable]
  apply congrArg Measure.sum
  funext p
  rcases p with ⟨N,r⟩
  by_cases hr : 0 < r ∧ r ≤ N
  · have hU : U (N,r) = angularBlackPortSlice N K r i ∩ B := by
      unfold U ordinaryAngularDegreeSlices
      rw [if_pos hr]
    have hF : f =ᵐ[rootPatchMeasure.restrict (U (N,r))] angularLabelAtRank r := by
      filter_upwards [ae_restrict_mem (hM (N,r))] with d hd
      have hp := (ordinaryAngularDegreeSlices_mem K i (N,r) d hi hKi).mp hd.1
      change angularLabelAtRank (ordinaryAngularPhysicalRank d.1 i) d = _
      rw [(Prod.mk.inj hp.2).2]
    rw [Measure.map_congr hF,hU]
    exact angularBlackPortSlice_redBit_label_symmetric N K r i b hr.1 hr.2
  · simp only [U,ordinaryAngularDegreeSlices,hr,if_false,empty_inter,Measure.restrict_empty,
      Measure.map_zero]

end WP.V5.Brownian.BC.OrdinaryOffspring
