import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperNormalizedLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourHeightProbability

/-! The signed original contour admits the same-root retained-child
pruning with an error vanishing in probability at its exact quarter-power scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open MeasureTheory Set Filter WP.V5.Brownian.BC.Geometry

private abbrev PhysicalLabelSource (N : ℕ) := FiniteForestSeed × Fin (N + 1)

private def physicalLabelSourceMeasure (N : ℕ) : Measure (PhysicalLabelSource N) :=
  (authorConditionedForestLaw (N + 1)).prod (uniformForestCycle N)

private theorem physicalLabelSourceMeasure_probability (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (physicalLabelSourceMeasure N) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_cyclicForestReadout N).aemeasurable).mp
    (finiteAnySideCandidateJoint_probability N hN)

private theorem physicalLabelSourceMeasure_ae_support (N : ℕ) :
    ∀ᵐ x ∂physicalLabelSourceMeasure N, ForestCellSupport x.1 := by
  rw [physicalLabelSourceMeasure,actual_author_conditionedForestLaw]
  exact (Measure.quasiMeasurePreserving_fst (μ := finiteConditionedForestLaw (N + 1))
    (ν := uniformForestCycle N)).ae (actual_finiteConditionedForestLaw_ae_support (N + 1))

private def physicalLabelSourceTree (N : ℕ) (x : PhysicalLabelSource N) : FiniteTree :=
  forestRerootTree x.1 x.2.val

private theorem physicalLabelSourceTree_eq (N : ℕ) :
    physicalLabelSourceTree N = forgetMark ∘ Prod.fst ∘ cyclicForestReadout N := by
  funext x
  exact (forestRerootTree_underlying x.1 x.2.val).symm

private theorem measurable_physicalLabelSourceTree (N : ℕ) :
    Measurable (physicalLabelSourceTree N) := by
  rw [physicalLabelSourceTree_eq]
  exact measurable_forgetMark.comp (measurable_cyclicForestReadout N).fst

private theorem physicalLabelSourceTree_law (N : ℕ) (hN : 0 < N) :
    (physicalLabelSourceMeasure N).map (physicalLabelSourceTree N) = fixedSizeTreeMeasure 0 N := by
  rw [physicalLabelSourceTree_eq]
  change (physicalLabelSourceMeasure N).map
    (forgetMark ∘ (fun x => (cyclicForestReadout N x).1)) = _
  rw [← Measure.map_map measurable_forgetMark (measurable_cyclicForestReadout N).fst]
  change ((physicalLabelSourceMeasure N).map (Prod.fst ∘ cyclicForestReadout N)).map
    forgetMark = _
  rw [← Measure.map_map measurable_fst (measurable_cyclicForestReadout N)]
  change ((finiteAnySideCandidateJoint N).map Prod.fst).map forgetMark = _
  rw [finiteAnySideCandidateJoint_first_marginal N hN,markedCodeLaw_forget]

private theorem physicalLabelSourceMeasure_ae_noRight (N : ℕ) (hN : 0 < N) :
    ∀ᵐ x ∂physicalLabelSourceMeasure N, noRightCubicAngles (physicalLabelSourceTree N x) := by
  have hA := fixedSizeTreeMeasure_ae_noRightCubicAngles N
  rw [← physicalLabelSourceTree_law N hN] at hA
  exact ae_of_ae_map (measurable_physicalLabelSourceTree N).aemeasurable hA

private def physicalLabelSmallAngle (N : ℕ) : Set (PhysicalLabelSource N) :=
  (physicalLabelSourceTree N) ⁻¹' originalContourSmallAngleEvent (originalContourAngleCutoff N)

private theorem physicalLabelSource_smallAngle_probability_vanishes :
    Tendsto (fun k : ℕ => (physicalLabelSourceMeasure (k + 1)).real
      (physicalLabelSmallAngle (k + 1))) atTop (𝓝 0) := by
  refine (original_fixedSize_small_angle_vanishes.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun k => ?_)
  have h := physicalLabelSourceTree_law (k + 1) (Nat.succ_pos _)
  rw [Function.comp_apply,measureReal_def,← h,Measure.map_apply
    (measurable_physicalLabelSourceTree _) (measurableSet_originalContourSmallAngleEvent _)]
  rfl

/-- The actual angle-zero source and physical rank admit the same-root
pruning of their real retained child with uniform signed label error at most ε. -/
def actualRetainedContourLabelsClose (N : ℕ) (δ : ℝ) : Set (PhysicalLabelSource N) :=
  {x | ∃ (m : ℕ) (C : CompleteDecoration) (t : FiniteTree),
    jointCode (N + 1) x.1 = Sum.inr (C,t) ∧
    let g := (successorFiniteForest^[m]) x.1
    ∃ k : Fin ((fullForestTree g).1.numLeaves + 1),
      forestUpTree g = t ∧ forestRerootTree g k.val = physicalLabelSourceTree N x ∧
      k.val < t.1.numLeaves ∧
      let T := forestRerootTree g k.val
      ∃ v : NodeIndex T.1,
        let u := ComponentPruning.packAngleTree
          (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
        ∀ s : I, |((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * finiteSignedLabelVisitValue T s -
          ((u.1.numLeaves : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * finiteSignedLabelVisitValue u s| ≤ δ}

private theorem labelProbability_strict_reroot (d : FiniteForestSeed) (k : ℕ)
    (h : ForestCellSupport d) :
    StrictAdmissible 0 (forestRerootTree d k).1 (forestRerootTree d k).2 := by
  induction k with
  | zero => exact fullForestTree_strict d h.1 h.2
  | succ k ih => exact (successorCoordinates_free_iff _ _).mpr ih

private theorem physicalLabelSource_has_close_retained_contour (N A : ℕ) (hNpos : 0 < N) (δ : ℝ)
    (hRate : (12 * (A : ℝ)) * (((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
      (2 * (2 * Real.log (Real.pi / (2 * originalContourAngleCutoff N))))) ≤ δ)
    (x : PhysicalLabelSource N) (hCells : ForestCellSupport x.1)
    (hRight : noRightCubicAngles (physicalLabelSourceTree N x))
    (hGood : x ∈ recordedChildRootGood N A) (hAngle : x ∉ physicalLabelSmallAngle N) :
    x ∈ actualRetainedContourLabelsClose N δ := by
  have hN : forestLeafCount x.1 = N + 1 := hGood.1
  let e := finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size x.1))
  obtain ⟨p,C,hC,hBig,hA,hSlot⟩ := (recordedChildRootGood_iff N A x.1 x.2 hN).mp hGood
  obtain ⟨m,k,hSize,hRoot,hBlack,hSupport,hUp,hK⟩ :=
    actual_forest_rotate_physical_root_into_upper x.1 p (e x.2) hSlot hCells hRight
  let g := (successorFiniteForest^[m]) x.1
  let P : BlackPort g.1 := ⟨.inl (),hBlack⟩
  have hPort : g.2.2 P = forestUpTree g := (forestSlotTree_black g _ hBlack).symm
  have hBig' : (N + 1)/2 < (g.2.2 P).1.numLeaves := by rwa [hPort,hUp]
  have hCount : forestLeafCount g = N + 1 := hSize.trans hN
  let D := completeForPort g.1 P g.2
  have hCode : jointCode (N + 1) g = Sum.inr (D,forestUpTree g) := by
    rw [jointCode_of_big _ g hCount P hBig',hPort]
  have hChild := (actual_recorded_child_size _ x.1 hN C (x.1.2.2 p) hC).1
  have hChild' := (actual_recorded_child_size _ g hCount D (forestUpTree g) hCode).1
  have hSame : completeSideMass D = completeSideMass C := by
    rw [hUp,hChild] at hChild'
    have := (x.1.2.2 p).1.numLeaves_pos
    omega
  let ε := originalContourAngleCutoff N
  have hε : 0 < ε := originalContourAngleCutoff_pos N
  have hCut : ε ≤ Real.pi / 2 := by
    unfold ε originalContourAngleCutoff
    have hRealN : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    have hCube : (2 : ℝ) ≤ ((N : ℝ) + 1)^3 := calc
      2 ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hCube
  have hCutEvent : forestRerootTree g k.val ∉ originalContourSmallAngleEvent ε := by
    rw [hRoot]
    exact hAngle
  obtain ⟨v,hV⟩ := actual_recorded_upper_normalized_label_bound N g hCount D hCode k
    hK hBlack hSupport.1 hSupport.2 (labelProbability_strict_reroot g k.val hSupport)
    ε hε hCut hCutEvent
  refine ⟨m,C,x.1.2.2 p,hC,k,hUp,hRoot,hUp ▸ hK,v,fun s => (hV s).trans ?_⟩
  apply le_trans _ hRate
  have hLog : 0 ≤ Real.log (Real.pi / (2 * ε)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  gcongr
  omega

/-- Uniform normalized signed label transfer holds in probability on the
literal original marked forest and uniform physical leaf root law. -/
theorem actual_original_retained_child_contour_labels_probability :
    ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      1 - η ≤ ((authorConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).real
        (actualRetainedContourLabelsClose (k + 1) δ) := by
  intro δ hδ η hη
  obtain ⟨A,hA⟩ := original_recorded_large_child_contains_physical_root (η / 2) (half_pos hη)
  have hScaled := original_signed_label_cutoff_scale_vanishes.comp (tendsto_add_atTop_nat 1)
  have hRate := hScaled.const_mul (12 * (A : ℝ))
  rw [mul_zero] at hRate
  filter_upwards [hA,(tendsto_order.mp hRate).2 δ hδ,
    (tendsto_order.mp physicalLabelSource_smallAngle_probability_vanishes).2 (η / 2) (half_pos hη)]
    with k hMass hSmall hBad
  let μ := physicalLabelSourceMeasure (k + 1)
  let : IsProbabilityMeasure μ := physicalLabelSourceMeasure_probability _ (Nat.succ_pos _)
  have hG : 1 - η / 2 ≤ μ.real (recordedChildRootGood (k + 1) A) := hMass
  have hS : μ.real (physicalLabelSmallAngle (k + 1)) < η / 2 := hBad
  have hBound : μ.real (recordedChildRootGood (k + 1) A) ≤
      μ.real (actualRetainedContourLabelsClose (k + 1) δ ∪ physicalLabelSmallAngle (k + 1)) := by
    apply ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [physicalLabelSourceMeasure_ae_support (k + 1),
      physicalLabelSourceMeasure_ae_noRight (k + 1) (Nat.succ_pos _)] with x hCell hRight hx
    by_cases hc : x ∈ physicalLabelSmallAngle (k + 1)
    · exact Or.inr hc
    · exact Or.inl (physicalLabelSource_has_close_retained_contour (k + 1) A (Nat.succ_pos _) δ
        hSmall.le x hCell hRight hx hc)
  have hU := hBound.trans (measureReal_union_le (μ := μ)
    (actualRetainedContourLabelsClose (k + 1) δ) (physicalLabelSmallAngle (k + 1)))
  change 1 - η ≤ μ.real (actualRetainedContourLabelsClose (k + 1) δ)
  linarith

end WP.V5.Brownian.BC.FiniteForestCoding
