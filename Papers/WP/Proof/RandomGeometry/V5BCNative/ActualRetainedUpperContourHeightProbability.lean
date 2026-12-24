import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRecordedChildRootProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRecordedUpperChildRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourHeightBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideFirstMarginal

/-! The genuine angle - zero forest/physical - root measure admits the
same - root retained - child height splice with error tending to zero in probability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open MeasureTheory Set Filter WP.V5.Brownian.BC.Geometry

private abbrev actualPhysicalRootedForest (N : ℕ) := FiniteForestSeed × Fin (N + 1)

private def actualPhysicalRootedForestLaw (N : ℕ) : Measure (actualPhysicalRootedForest N) :=
  (authorConditionedForestLaw (N + 1)).prod (uniformForestCycle N)

private theorem actualPhysicalRootedForestLaw_probability (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (actualPhysicalRootedForestLaw N) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_cyclicForestReadout N).aemeasurable).mp
    (finiteAnySideCandidateJoint_probability N hN)

private theorem actualPhysicalRootedForestLaw_ae_support (N : ℕ) :
    ∀ᵐ x ∂actualPhysicalRootedForestLaw N, ForestCellSupport x.1 := by
  rw [actualPhysicalRootedForestLaw,actual_author_conditionedForestLaw]
  exact (Measure.quasiMeasurePreserving_fst (μ := finiteConditionedForestLaw (N + 1))
    (ν := uniformForestCycle N)).ae (actual_finiteConditionedForestLaw_ae_support (N + 1))

private theorem actualPhysicalRootedForestLaw_ae_noRight (N : ℕ) (hN : 0 < N) :
    ∀ᵐ x ∂actualPhysicalRootedForestLaw N,
      noRightCubicAngles (forestRerootTree x.1 x.2.val) := by
  let mark (x : actualPhysicalRootedForest N) := (cyclicForestReadout N x).1
  have hM : Measurable mark := (measurable_cyclicForestReadout N).fst
  have hLaw : (actualPhysicalRootedForestLaw N).map mark = markedCodeLaw 0 N := by
    rw [show mark = Prod.fst ∘ cyclicForestReadout N from rfl,
      ← Measure.map_map measurable_fst (measurable_cyclicForestReadout N)]
    exact finiteAnySideCandidateJoint_first_marginal N hN
  have hA := markedCodeLaw_ae_noRightCubicAngles N
  rw [← hLaw] at hA
  have he := (ae_map_iff hM.aemeasurable
    (measurable_forgetMark measurableSet_noRightCubicAngles)).mp hA
  filter_upwards [he] with x hx
  rw [← forestRerootTree_underlying x.1 x.2.val]
  exact hx

/-- A source pair admits the actual same - root pruning in an original
cyclic chart, retaining exactly its recorded native child. -/
def actualRetainedContourHeightClose (N : ℕ) (ε : ℝ) : Set (actualPhysicalRootedForest N) :=
  {x | ∃ (m : ℕ) (C : CompleteDecoration) (t : FiniteTree),
     jointCode (N + 1) x.1 = Sum.inr (C,t) ∧
     let g := (successorFiniteForest^[m]) x.1
     ∃ k : Fin ((fullForestTree g).1.numLeaves + 1),
       forestUpTree g = t ∧
       forestRerootTree g k.val = forestRerootTree x.1 x.2.val ∧
       k.val < t.1.numLeaves ∧
       let T := forestRerootTree g k.val
       ∃ v : NodeIndex T.1,
         dist (finiteNormalizedContourHeight T)
           (finiteNormalizedContourHeight (ComponentPruning.packAngleTree
             (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v)))) ≤ ε}

private theorem strict_actual_rerooted_tree (d : FiniteForestSeed) (k : ℕ)
    (h : ForestCellSupport d) :
    StrictAdmissible 0 (forestRerootTree d k).1 (forestRerootTree d k).2 := by
  induction k with
  | zero => exact fullForestTree_strict d h.1 h.2
  | succ k ih => exact (successorCoordinates_free_iff _ _).mpr ih

private theorem recordedChildRootGood_retainedContourHeightClose (N A : ℕ) (ε : ℝ)
    (hε : (8 * (A : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) ≤ ε) (x : actualPhysicalRootedForest N)
    (hCells : ForestCellSupport x.1)
    (hRight : noRightCubicAngles (forestRerootTree x.1 x.2.val))
    (hGood : x ∈ recordedChildRootGood N A) : x ∈ actualRetainedContourHeightClose N ε := by
  have hN : forestLeafCount x.1 = N + 1 := hGood.1
  let e := finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size x.1))
  obtain ⟨p,C,hC,hBig,hA,hSlot⟩ := (recordedChildRootGood_iff N A x.1 x.2 hN).mp hGood
  obtain ⟨m,k,hSize,hRoot,hBlack,hSupport,hUp,hK⟩ :=
    actual_forest_rotate_physical_root_into_upper x.1 p (e x.2) hSlot hCells hRight
  let g := (successorFiniteForest^[m]) x.1
  let P : BlackPort g.1 := ⟨.inl (),hBlack⟩
  have hPort : g.2.2 P = forestUpTree g :=
    (forestSlotTree_black g _ hBlack).symm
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
  obtain ⟨v,hV⟩ := actual_rerooted_upper_child_contour_height_bound N g hCount D hCode k
    hK hBlack hSupport.1 hSupport.2 (strict_actual_rerooted_tree g k.val hSupport)
  refine ⟨m,C,x.1.2.2 p,hC,k,hUp,hRoot,hUp ▸ hK,v,hV.trans ?_⟩
  apply le_trans _ hε
  gcongr
  omega

/-- On the exact original angle - zero forest/root source the simultaneous
same - time height error of the genuine retained - child pruning vanishes in probability. -/
theorem actual_original_retained_child_contour_height_probability :
    ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      1 - η ≤ ((authorConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).real
        (actualRetainedContourHeightClose (k + 1) ε) := by
  intro ε hε η hη
  obtain ⟨A,hA⟩ := original_recorded_large_child_contains_physical_root η hη
  have hScale : Tendsto (fun k : ℕ => Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hRate : Tendsto
      (fun k : ℕ => (8 * (A : ℝ) + 4) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hScale).const_mul (8 * (A : ℝ) + 4)
  filter_upwards [hA, (tendsto_order.mp hRate).2 ε hε] with k hMass hSmall
  let μ := actualPhysicalRootedForestLaw (k + 1)
  let : IsProbabilityMeasure μ := actualPhysicalRootedForestLaw_probability _ (by omega)
  have hLarge : 1 - η ≤ μ.real (recordedChildRootGood (k + 1) A) := hMass
  refine hLarge.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
  filter_upwards [actualPhysicalRootedForestLaw_ae_support (k + 1),
    actualPhysicalRootedForestLaw_ae_noRight (k + 1) (by omega)] with x hCell hRight
  exact recordedChildRootGood_retainedContourHeightClose (k + 1) A ε hSmall.le x hCell hRight

end WP.V5.Brownian.BC.FiniteForestCoding
