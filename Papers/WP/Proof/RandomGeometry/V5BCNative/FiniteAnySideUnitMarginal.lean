import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideJointSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.ForestRefresh

/-! The smallest literal finite case of the marked probability dictionary.
The two initial leaves are cycled, and the original independent marked
triangle area point has the same law as in the marked code. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open MeasureTheory Set Common Common.Followup VertexRoot FiniteUniformRootMark
open FiniteForestCoding FiniteAnySidePriorProposal RootPrefixGeometry AreaPointAugmentation
open WP.V5.Brownian.BC.Geometry CyclicReroot
open scoped ENNReal

private def nilIndexEquiv : Fin 2 ≃ Index (.nil : Shape) :=
  (leafOrder (.nil : Shape)).symm.trans
    (Equiv.ofBijective Sum.inr
      ⟨Sum.inr_injective,by
        rintro (c | i)
        · exact Empty.elim c
        · exact ⟨i,rfl⟩⟩)

private def nilMarkAt (i : Index (.nil : Shape)) (z : Triangle) : MarkedCode :=
  ⟨.nil,WP.V5.BC.emptyCoordinates,i,⟨0,indexDegree_pos i⟩,z⟩

private def nilCyclicMarkAt (p : Fin 2 × Triangle) : MarkedCode :=
  nilMarkAt (nilIndexEquiv p.1) p.2

private theorem measurable_nilMarkAt : Measurable (fun p : Index (.nil : Shape) × Triangle =>
    nilMarkAt p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro i
  let m (z : Triangle) : Mark (.nil : Shape) := ⟨i,⟨0,indexDegree_pos i⟩,z⟩
  have hm : Measurable m := (WP.V5.BC.measurable_sigma_inclusion i).comp
    (measurable_const.prodMk measurable_id)
  exact (WP.V5.BC.measurable_sigma_inclusion (.nil : Shape)).comp
    (measurable_const.prodMk hm)

private theorem measurable_nilCyclicMarkAt : Measurable nilCyclicMarkAt :=
  measurable_nilMarkAt.comp ((measurable_of_countable nilIndexEquiv).comp measurable_fst |>.prodMk
    measurable_snd)

private theorem shape_eq_nil_of_one_leaf (s : Shape) (h : s.numLeaves = 1) :
    s = .nil := by
  cases s with
  | nil => rfl
  | node a l r =>
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    simp only [BinaryTree.numLeaves] at h
    omega

private theorem fixedSizeTreeMeasure_one : fixedSizeTreeMeasure 0 1 = Measure.dirac finiteEmptyTree := by
  let μ := fixedSizeTreeMeasure 0 1
  letI : IsProbabilityMeasure μ := fixedSize_probability ⟨0,le_rfl,Real.pi_pos⟩ 1 (by decide)
  have h : ∀ᵐ t ∂μ, t = finiteEmptyTree := by
    apply Measure.ae_smul_measure
    apply Measure.ae_sum_iff.mpr
    intro s
    split_ifs with hs
    · apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable
        (measurableSet_singleton finiteEmptyTree)).mpr
      obtain rfl := shape_eq_nil_of_one_leaf s hs
      filter_upwards [] with x
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    · simp
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => finiteEmptyTree) := Measure.map_congr h
    _ = Measure.dirac finiteEmptyTree := by simp

private theorem once_cyclic_nil (k : Fin 2) (z : Triangle) :
    cyclicMarkedCode (nilCyclicMarkAt (k,z)) = nilCyclicMarkAt ((finRotate 2).symm k,z) := by
  fin_cases k <;>
    refine Sigma.ext (by rfl) (heq_of_eq (Prod.ext
      (Subsingleton.elim (α := Coordinates (.nil : Shape)) _ _) ?_)) <;>
    refine Sigma.ext (by rfl) (heq_of_eq (Prod.ext (Fin.ext ?_) rfl)) <;> rfl

private theorem nil_marked_every_code (q : MarkedCode) (h : q.1.numLeaves = 1) :
    ∃ k : Fin 2, q = nilCyclicMarkAt (k,q.2.2.2.2) := by
  rcases q with ⟨s,x,i,j,z⟩
  obtain rfl : s = .nil := shape_eq_nil_of_one_leaf s h
  obtain ⟨k,rfl⟩ := nilIndexEquiv.surjective i
  refine ⟨k,Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _) ?_))⟩
  refine Sigma.ext (by rfl) (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
  ·
    have hj := j.isLt
    have hD : indexDegree (nilIndexEquiv k) = 1 := by fin_cases k <;> rfl
    have h1 := hj.trans_le (le_of_eq hD)
    change j.val = 0
    omega

private theorem map_uniformForestCycle_one_equiv (e : Equiv.Perm (Fin 2)) :
    (uniformForestCycle 1).map e = uniformForestCycle 1 := by
  have hm := measurable_of_countable e
  rw [uniformForestCycle,Measure.map_smul _ hm.aemeasurable]
  congr 1
  ext S hS
  rw [Measure.map_apply hm hS,Measure.count_apply (hm hS),Measure.count_apply hS,
    Set.encard_preimage_of_bijective e.bijective]

private theorem nilCyclicMarkAt_iterate (q : MarkedCode) (h : q.1.numLeaves = 1) :
    (uniformForestCycle 1).map (fun k : Fin 2 => (cyclicMarkedCode^[k.val]) q) =
      (uniformForestCycle 1).map (fun k => nilCyclicMarkAt (k,q.2.2.2.2)) := by
  obtain ⟨i,hi⟩ := nil_marked_every_code q h
  let z := q.2.2.2.2
  let f (k : Fin 2) := nilCyclicMarkAt (k,z)
  have hf : Measurable f := measurable_of_countable _
  have hEq : ∃ e : Equiv.Perm (Fin 2), ∀ k : Fin 2, (cyclicMarkedCode^[k.val]) q = f (e k) := by
    fin_cases i
    · refine ⟨Equiv.refl _,fun k => ?_⟩
      fin_cases k
      · exact hi
      · have h := once_cyclic_nil (0 : Fin 2) z
        exact (congrArg cyclicMarkedCode hi).trans h
    · refine ⟨(finRotate 2).symm,fun k => ?_⟩
      fin_cases k
      · exact hi
      · have h := once_cyclic_nil (1 : Fin 2) z
        exact (congrArg cyclicMarkedCode hi).trans h
  obtain ⟨e,he⟩ := hEq
  change (uniformForestCycle 1).map (fun k : Fin 2 => (cyclicMarkedCode^[k.val]) q) =
    (uniformForestCycle 1).map f
  rw [funext he]
  change (uniformForestCycle 1).map (f ∘ e) = _
  rw [← Measure.map_map hf (measurable_of_countable _),map_uniformForestCycle_one_equiv]

private theorem nil_index_uniform :
    (uniformForestCycle 1).map nilIndexEquiv = uniformIndex (.nil : Shape) := by
  have hm := measurable_of_countable nilIndexEquiv
  rw [uniformForestCycle,uniformIndex,Measure.map_smul _ hm.aemeasurable]
  have hc : (Measure.count : Measure (Fin 2)).map nilIndexEquiv = Measure.count := by
    ext S hS
    rw [Measure.map_apply hm hS,Measure.count_apply (hm hS),Measure.count_apply hS,
      Set.encard_preimage_of_bijective nilIndexEquiv.bijective]
  rw [hc]
  norm_num [BinaryTree.numLeaves]

private theorem nil_attachCornerPoint (i : Index (.nil : Shape)) :
    (attachCornerPoint i).map
      (fun m : Mark (.nil : Shape) => (⟨.nil,WP.V5.BC.emptyCoordinates,m⟩ : MarkedCode)) =
      triangleProbability.map (nilMarkAt i) := by
  letI := triangleProbability_probability
  let f (m : Mark (.nil : Shape)) : MarkedCode := ⟨.nil,WP.V5.BC.emptyCoordinates,m⟩
  have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion _).comp
    (measurable_const.prodMk measurable_id)
  have hD : indexDegree i = 1 := by
    obtain ⟨k,rfl⟩ := nilIndexEquiv.surjective i
    fin_cases k <;> rfl
  let k : Fin (indexDegree i) := ⟨0,indexDegree_pos i⟩
  have hU : uniformIndexCorner i = Measure.dirac k := by
    letI : Subsingleton (Fin (indexDegree i)) := by rw [hD]; infer_instance
    have hReal : (indexDegree i : ℝ≥0∞) = 1 := by exact_mod_cast hD
    rw [uniformIndexCorner,Subsingleton.count_eq_dirac k,hReal,inv_one,one_smul]
  unfold attachCornerPoint
  change (((uniformIndexCorner i).prod triangleProbability).map (Sigma.mk i)).map f = _
  rw [Measure.map_map hf (WP.V5.BC.measurable_sigma_inclusion i),hU,Measure.dirac_prod]
  have hMk : Measurable (Prod.mk k : Triangle → Fin (indexDegree i) × Triangle) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map (hf.comp (WP.V5.BC.measurable_sigma_inclusion i)) hMk]
  rfl

private theorem markedCodeLaw_one_cyclic :
    markedCodeLaw 0 1 = ((uniformForestCycle 1).prod triangleProbability).map nilCyclicMarkAt := by
  letI := triangleProbability_probability
  let f (m : Mark (.nil : Shape)) : MarkedCode := ⟨.nil,WP.V5.BC.emptyCoordinates,m⟩
  have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion _).comp
    (measurable_const.prodMk measurable_id)
  unfold markedCodeLaw
  rw [fixedSizeTreeMeasure_one,Measure.dirac_bind measurable_attachMark]
  change ((uniformIndex (.nil : Shape)).bind attachCornerPoint).map f = _
  rw [AreaPointAugmentation.product_map_as_bind _ _ _ measurable_nilCyclicMarkAt]
  have hMark : Measurable (fun i : Index (.nil : Shape) =>
      triangleProbability.map (nilMarkAt i)) := measurable_of_countable _
  have hAttach : Measurable (attachCornerPoint (s := (.nil : Shape))) := measurable_of_countable _
  ext S hS
  rw [Measure.map_apply hf hS,Measure.bind_apply (hf hS) hAttach.aemeasurable]
  have hSec : Measurable (fun k : Fin 2 =>
      triangleProbability.map (fun z => nilCyclicMarkAt (k,z))) := measurable_of_countable _
  rw [Measure.bind_apply hS hSec.aemeasurable,← nil_index_uniform,
    lintegral_map (measurable_of_countable _) (measurable_of_countable nilIndexEquiv)]
  apply lintegral_congr
  intro k
  have h := congrArg (fun μ : Measure MarkedCode => μ S) (nil_attachCornerPoint (nilIndexEquiv k))
  rwa [Measure.map_apply hf hS] at h

private theorem conditionedForest_point_marginal (n : ℕ) (hn : n = 2) :
    (authorConditionedForestLaw n).map forestPoint = triangleProbability := by
  subst n
  have hP := finiteAnySideCandidateJoint_probability 1 (by decide)
  letI : IsProbabilityMeasure (finiteAnySideCandidateJoint 1) := hP
  letI hμ : IsProbabilityMeasure (authorConditionedForestLaw 2) := by
    rw [← finiteAnySideCandidateJoint_snd 1]
    infer_instance
  have h := actual_authorConditionedForestLaw_point_refresh 2
  ext S hS
  rw [Measure.map_apply measurable_forestPoint hS]
  rw [← h,Measure.bind_apply (measurable_forestPoint hS) measurable_forestPointKernel.aemeasurable]
  have he (d : FiniteForestSeed) :
      forestPointKernel d (forestPoint ⁻¹' S) = triangleProbability S := by
    rw [forestPointKernel,Measure.map_apply (by
      exact measurable_replaceForestPoint.comp (measurable_const.prodMk measurable_id))
        (measurable_forestPoint hS)]
    rfl
  simp_rw [he]
  simp

private theorem candidate_first_one :
    (finiteAnySideCandidateJoint 1).map Prod.fst = markedCodeLaw 0 1 := by
  let μ := authorConditionedForestLaw 2
  let ν := uniformForestCycle 1
  let I (p : FiniteForestSeed × Fin 2) :=
    (cyclicMarkedCode^[p.2.val]) (fullForestMarkedCode p.1)
  letI : IsProbabilityMeasure ν := by
    constructor
    change uniformForestCycle 1 Set.univ = 1
    rw [uniformForestCycle,Measure.smul_apply,Measure.count_univ]
    norm_num [ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  letI := triangleProbability_probability
  have hI : Measurable I := measurable_fst.comp (measurable_cyclicForestReadout 1)
  unfold finiteAnySideCandidateJoint
  rw [Measure.map_map measurable_fst (measurable_cyclicForestReadout 1)]
  change (μ.prod ν).map I = markedCodeLaw 0 1
  rw [product_map_as_bind _ _ _ hI,markedCodeLaw_one_cyclic]
  have hS : ∀ᵐ d ∂μ, ForestCellSupport d ∧ forestLeafCount d = 2 := by
    rw [show μ = finiteConditionedForestLaw 2 from actual_author_conditionedForestLaw 2]
    exact (actual_finiteConditionedForestLaw_ae_support 2).and
      (actual_finiteConditionedForestLaw_ae_size 2)
  have hChange : μ.bind (fun d => ν.map (fun k => I (d,k))) =
      μ.bind (fun d => ν.map (fun k => nilCyclicMarkAt (k,forestPoint d))) := by
    apply Measure.bind_congr_right
    filter_upwards [hS] with d ⟨hc,hN⟩
    have hsize := (fullForestMarkedCode_represents d hc.1 hc.2).2.1
    have h1 : (fullForestMarkedCode d).1.numLeaves = 1 := by omega
    exact nilCyclicMarkAt_iterate _ h1
  rw [hChange]
  have hSwap : (triangleProbability.prod ν).map Prod.swap = ν.prod triangleProbability :=
    Measure.measurePreserving_swap.map_eq
  change _ = (ν.prod triangleProbability).map nilCyclicMarkAt
  rw [← hSwap,Measure.map_map measurable_nilCyclicMarkAt measurable_swap]
  rw [product_map_as_bind _ _ _ (measurable_nilCyclicMarkAt.comp measurable_swap)]
  let K (z : Triangle) := ν.map (fun k => nilCyclicMarkAt (k,z))
  have hK : Measurable K := measurable_map_sections _ _ (measurable_nilCyclicMarkAt.comp measurable_swap)
  change μ.bind (fun d => K (forestPoint d)) = triangleProbability.bind K
  calc
    _ = (μ.map forestPoint).bind K := (bind_after_map _ _ _ measurable_forestPoint hK).symm
    _ = _ := congrArg (fun m : Measure Triangle => m.bind K)
      (conditionedForest_point_marginal 2 rfl)

/-- Exact first marginal of the original finite-any-side law at the
smallest physical size, including both possible initial leaves. -/
theorem finiteAnySideBase_one :
    ∃ joint : Measure (MarkedCode × FiniteForestSeed), IsProbabilityMeasure joint ∧
      joint.map Prod.fst = markedCodeLaw 0 1 ∧ joint.map Prod.snd = authorConditionedForestLaw 2 ∧
      ∀ᵐ p ∂joint, FiniteMarkedForestBaseRepresents p.1 p.2 :=
  ⟨finiteAnySideCandidateJoint 1,finiteAnySideCandidateJoint_probability 1 (by decide),
    candidate_first_one,finiteAnySideCandidateJoint_snd 1,finiteAnySideCandidateJoint_ae_representation 1⟩

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
