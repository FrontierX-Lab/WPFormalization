import Papers.WP.Proof.RandomGeometry.V5BCNative.Convolution.OrdinarySize

/-! The scalar convolution recurrence is DERIVED from the same actual finite
child product measure, by its actual measurable head/tail split. It is not
an abstract recursion substituted for the original child arrays. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope

instance ordinarySizeLaw_sfinite : SFinite ordinarySizeLaw := by unfold ordinarySizeLaw; infer_instance
instance sizeConvolution_sfinite (K : ℕ) : SFinite (sizeConvolution K) := by unfold sizeConvolution; infer_instance

def headSplit (K : ℕ) : (Fin (K+1) → FiniteTree) ≃ᵐ FiniteTree × (Fin K → FiniteTree) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => FiniteTree) 0

theorem headSplit_measurePreserving (K : ℕ) :
    MeasurePreserving (headSplit K) (Measure.pi (fun _ : Fin (K+1) => ordinaryChildLaw))
      (ordinaryChildLaw.prod (Measure.pi (fun _ : Fin K => ordinaryChildLaw))) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => ordinaryChildLaw) 0

def sumAfterSplit (K : ℕ) (q : FiniteTree × (Fin K → FiniteTree)) : ℕ :=
  q.1.1.numLeaves + arrayLeafCount K q.2

theorem measurable_sumAfterSplit (K : ℕ) : Measurable (sumAfterSplit K) :=
  (measurable_nonrootLeaves.comp measurable_fst).add
    ((measurable_arrayLeafCount K).comp measurable_snd)

theorem arrayLeafCount_headSplit (K : ℕ) (c : Fin (K+1) → FiniteTree) :
    arrayLeafCount (K+1) c = sumAfterSplit K (headSplit K c) := by
  change (∑ i : Fin (K+1), (c i).1.numLeaves) =
    (c 0).1.numLeaves + ∑ i : Fin K, (c ((0:Fin (K+1)).succAbove i)).1.numLeaves
  simp only [Fin.sum_univ_succ,Fin.succAbove_zero]

theorem sizeConvolution_headSplit (K : ℕ) :
    sizeConvolution (K+1) =
      (ordinaryChildLaw.prod (Measure.pi (fun _ : Fin K => ordinaryChildLaw))).map (sumAfterSplit K) := by
  have hf : arrayLeafCount (K+1) = sumAfterSplit K ∘ headSplit K :=
    funext (arrayLeafCount_headSplit K)
  rw [sizeConvolution,hf,
    ← Measure.map_map (measurable_sumAfterSplit K) (headSplit K).measurable,
    (headSplit_measurePreserving K).map_eq]

theorem sizeConvolution_step (K : ℕ) :
    sizeConvolution (K+1) = (ordinarySizeLaw.prod (sizeConvolution K)).map
      (fun q : ℕ × ℕ => q.1+q.2) := by
  have ha : Measurable (fun q : ℕ × ℕ => q.1+q.2) := measurable_fst.add measurable_snd
  rw [sizeConvolution_headSplit,ordinarySizeLaw,sizeConvolution,
    Measure.map_prod_map ordinaryChildLaw (Measure.pi (fun _ : Fin K => ordinaryChildLaw))
      measurable_nonrootLeaves (measurable_arrayLeafCount K),
    Measure.map_map ha (measurable_nonrootLeaves.prodMap (measurable_arrayLeafCount K))]
  rfl

theorem convolutionMass_succ_tsum (K n : ℕ) :
    convolutionMass (K+1) n = ∑' m : ℕ,
      if m ≤ n then ordinaryLeafMass m * convolutionMass K (n-m) else 0 := by
  classical
  have ha : Measurable (fun q : ℕ × ℕ => q.1+q.2) := measurable_fst.add measurable_snd
  have hS := measurableSet_singleton n
  rw [convolutionMass,sizeConvolution_step,Measure.map_apply ha hS,
    Measure.prod_apply (hS.preimage ha),ordinarySizeLaw_lintegral]
  apply tsum_congr
  intro m
  change (sizeConvolution K) {l : ℕ | m+l=n} * ordinaryLeafMass m = _
  by_cases h : m ≤ n
  · have he : {l : ℕ | m+l=n} = {n-m} := by ext l; simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]; omega
    rw [he,if_pos h]
    exact mul_comm _ _
  · have he : {l : ℕ | m+l=n} = ∅ := by ext l; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; omega
    rw [he,measure_empty,zero_mul,if_neg h]

end WP.V5.Brownian.BC.Convolution
