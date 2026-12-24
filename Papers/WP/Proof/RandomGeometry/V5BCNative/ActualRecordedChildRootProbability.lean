import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestChildRootRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideLeafShape
import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.RemainingSize

/-! A uniform original physical root lies in the recorded large child
with high probability, on the original conditioned finite forest product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common Common.Followup CyclicReroot VertexRoot StarFactor SelectedChildJoint
open FiniteAnySideBaseProposal
open OrdinaryOffspring FiniteAnySidePriorProposal
open MeasureTheory Set Filter WP.V5.Brownian.BC.Geometry
open scoped ENNReal Topology

local instance : MeasurableSpace Shape := ⊤
local instance : MeasurableSingletonClass Shape := ⟨fun _ => trivial⟩

private abbrev RootedForestFibre (p : PatchShape) :=
  (Coordinates p.shape × PatchRootMark p) × FiniteChildren p

private def storedChildShape (p : PatchShape) (f : BlackPort p → Shape)
    (i : LeafIndex p.shape) : Shape := by
  classical
  exact if h : p.redLeaf = some i then .nil else f ⟨i,h⟩

private theorem forestSlotTree_eq_storedChildShape (d : FiniteForestSeed)
    (i : LeafIndex d.1.shape) :
    (forestSlotTree d i).1 = storedChildShape d.1 (fun j => (d.2.2 j).1) i := by
  classical
  by_cases h : d.1.redLeaf = some i
  · rw [forestSlotTree_red d i h]
    simp [storedChildShape,h,finiteEmptyTree]
  · rw [forestSlotTree_black d i h]
    simp [storedChildShape,h]

private def rootSlotAtFiniteChildShapes (p : PatchShape) (f : BlackPort p → Shape)
    (k : ℕ) : Option (LeafIndex p.shape) :=
  let up := storedChildShape p f (.inl ())
  let down (i : LeafNodeIndex p.shape) := storedChildShape p f (.inr i)
  let T := swingLeft up (graftLeafShapes p.shape down)
  if h : k < T.numLeaves + 1 then some (forestShapeBoundarySlot p.shape up down ⟨k,h⟩)
  else none

private theorem rootSlotAtFiniteChildShapes_correct (d : FiniteForestSeed) (k : ℕ)
    (h : k < (fullForestTree d).1.numLeaves + 1) :
    rootSlotAtFiniteChildShapes d.1 (fun j => (d.2.2 j).1) k =
      some (forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d ⟨k,h⟩)) := by
  have hup : storedChildShape d.1 (fun j => (d.2.2 j).1) (.inl ()) = (forestUpTree d).1 :=
    (forestSlotTree_eq_storedChildShape d (.inl ())).symm
  have hdown : (fun i : LeafNodeIndex d.1.shape =>
      storedChildShape d.1 (fun j => (d.2.2 j).1) (.inr i)) =
      fun i => (forestDownTrees d i).1 :=
    funext (fun i => (forestSlotTree_eq_storedChildShape d (.inr i)).symm)
  unfold rootSlotAtFiniteChildShapes
  dsimp only
  rw [hup,hdown]
  have hRank : k < (swingLeft (forestUpTree d).1
      (graftLeafShapes d.1.shape (fun i => (forestDownTrees d i).1))).numLeaves + 1 := h
  rw [dite_eq_left hRank,forestPhysicalLeafSlot_from_shape,forestPhysicalLeafSlot_shape_only]

private theorem measurable_actual_root_slot_section (p : PatchShape) (i : LeafIndex p.shape)
    (k : ℕ) : MeasurableSet {z : RootedForestFibre p |
      rootSlotAtFiniteChildShapes p (fun j => (z.2 j).1) k = some i} := by
  have hShape : Measurable (fun t : FiniteTree => t.1) :=
    WP.V5.BC.measurable_sigma_sections _ (fun _ => measurable_const)
  have hArray : Measurable (fun z : RootedForestFibre p => fun j : BlackPort p => (z.2 j).1) :=
    Measurable.of_eval (fun j => hShape.comp ((measurable_pi_apply j).comp measurable_snd))
  let S : Set (BlackPort p → Shape) := {f | rootSlotAtFiniteChildShapes p f k = some i}
  have hS : MeasurableSet S := S.to_countable.measurableSet
  exact hArray hS

/-- Actual size conditioning, complete side budget, and the original
physical root falling into the stored large child's own boundary slot. -/
def recordedChildRootGood (N A : ℕ) : Set (FiniteForestSeed × Fin (N + 1)) :=
  {x | forestLeafCount x.1 = N + 1 ∧ ∃ i : BlackPort x.1.1,
    (N + 1) / 2 < (x.1.2.2 i).1.numLeaves ∧
    completeSideMass (completeForPort x.1.1 i x.1.2) ≤ A ∧
    rootSlotAtFiniteChildShapes x.1.1 (fun j => (x.1.2.2 j).1) x.2.val = some i.val}

private theorem measurableSet_recordedChildRootGood (N A : ℕ) :
    MeasurableSet (recordedChildRootGood N A) := by
  have hGood (k : Fin (N + 1)) : MeasurableSet {d : FiniteForestSeed |
      ∃ i : BlackPort d.1, (N + 1) / 2 < (d.2.2 i).1.numLeaves ∧
        completeSideMass (completeForPort d.1 i d.2) ≤ A ∧
        rootSlotAtFiniteChildShapes d.1 (fun j => (d.2.2 j).1) k.val = some i.val} := by
    apply measurableSet_setOfPred.mpr
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun z : RootedForestFibre p => ∃ i : BlackPort p,
      (N + 1)/2 < (z.2 i).1.numLeaves ∧ completeSideMass (completeForPort p i z) ≤ A ∧
      rootSlotAtFiniteChildShapes p (fun j => (z.2 j).1) k.val = some i.val)
    apply Measurable.exists
    intro i
    exact ((measurableSet_lt measurable_const
        (measurable_nonrootLeaves.comp ((measurable_pi_apply i).comp measurable_snd))).inter
        ((measurableSet_le (measurable_completeSideMass.comp (measurable_completeForPort p i))
          measurable_const).inter (measurable_actual_root_slot_section p i.val k.val))).mem
  have he : recordedChildRootGood N A =
      ⋃ k : Fin (N + 1), ({d : FiniteForestSeed |
        forestLeafCount d = N + 1} ∩ {d : FiniteForestSeed | ∃ i : BlackPort d.1,
          (N + 1)/2 < (d.2.2 i).1.numLeaves ∧ completeSideMass (completeForPort d.1 i d.2) ≤ A ∧
          rootSlotAtFiniteChildShapes d.1 (fun j => (d.2.2 j).1) k.val = some i.val}) ×ˢ {k} := by
    ext ⟨d,k⟩
    simp only [recordedChildRootGood,mem_ofPred_eq,mem_iUnion,mem_prod,mem_inter_iff,
      mem_singleton_iff]
    exact ⟨fun h => ⟨k,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun k => ((measurableSet_forestSize _).inter (hGood k)).prod
    (measurableSet_singleton _))

/-- On the original size event the Borel slot condition uses the actual
physical rank and the actual recorded large child, with no replacement. -/
theorem recordedChildRootGood_iff (N A : ℕ) (d : FiniteForestSeed) (k : Fin (N + 1))
    (hN : forestLeafCount d = N + 1) :
    let e := finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))
    (d,k) ∈ recordedChildRootGood N A ↔
      ∃ (i : BlackPort d.1) (C : CompleteDecoration),
        jointCode (N + 1) d = Sum.inr (C,d.2.2 i) ∧ (N + 1)/2 < (d.2.2 i).1.numLeaves ∧
        completeSideMass C ≤ A ∧
        forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k)) = i.val := by
  intro e
  have hK : k.val < (fullForestTree d).1.numLeaves + 1 := (e k).isLt
  have hSlot := rootSlotAtFiniteChildShapes_correct d k.val hK
  change _ = some (forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k))) at hSlot
  change (forestLeafCount d = N + 1 ∧ _) ↔ _
  simp only [hN,true_and,hSlot,Option.some.injEq]
  constructor
  · rintro ⟨i,hi,hA,hr⟩
    exact ⟨i,completeForPort d.1 i d.2,jointCode_of_big _ d hN i hi,hi,hA,hr⟩
  · rintro ⟨i,C,hC,hi,hA,hr⟩
    have hE := (jointCode_of_big _ d hN i hi).symm.trans hC
    have he : completeForPort d.1 i d.2 = C := congrArg Prod.fst (Sum.inr.inj hE)
    exact ⟨i,hi,he.symm ▸ hA,hr⟩

private def recordedChildBudget (N A : ℕ) : Set FiniteForestSeed :=
  {d | forestLeafCount d = N + 1} ∩ jointCode (N + 1) ⁻¹'
    (Sum.inr '' {x : CompleteDecoration × FiniteTree | completeSideMass x.1 ≤ A})

private theorem measurableSet_recordedChildBudget (N A : ℕ) :
    MeasurableSet (recordedChildBudget N A) :=
  (measurableSet_forestSize _).inter ((measurable_jointCode _)
    ((measurableSet_le (measurable_completeSideMass.comp measurable_fst)
      measurable_const).inr_image))

private theorem actual_uniformForestCycle_probability (N : ℕ) :
    IsProbabilityMeasure (uniformForestCycle N) := by
  constructor
  rw [uniformForestCycle,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe,smul_eq_mul]
  have h0 : (((N + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  simpa only [Nat.cast_add,Nat.cast_one] using
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top (N + 1))

private theorem recordedChildRootGood_mass_lower (N A : ℕ) :
    ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 - A : ℕ) : ℝ≥0∞) *
      finiteConditionedForestLaw (N + 1) (recordedChildBudget N A) ≤
        ((finiteConditionedForestLaw (N + 1)).prod (uniformForestCycle N))
          (recordedChildRootGood N A) := by
  let := actual_uniformForestCycle_probability N
  let c : ℝ≥0∞ := ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 - A : ℕ) : ℝ≥0∞)
  change c * _ ≤ _
  rw [Measure.prod_apply (measurableSet_recordedChildRootGood N A),
    ← lintegral_indicator_const (measurableSet_recordedChildBudget N A) c]
  apply lintegral_mono
  intro d
  by_cases hd : d ∈ recordedChildBudget N A
  · rw [indicator_of_mem hd]
    obtain ⟨hN,⟨⟨C,t⟩,hA,hRecorded⟩⟩ := hd
    have hC : jointCode (N + 1) d = Sum.inr (C,t) := hRecorded.symm
    have hMem : jointCode (N + 1) d ∈ (Sum.inr : _ → JointCemetery) '' {(C,t)} := by
      rw [hC]
      exact ⟨(C,t),by simp,rfl⟩
    obtain ⟨p,hBig,hPair⟩ := (jointCode_live_iff (N + 1) d hN {(C,t)}).mp hMem
    have hChild : (d.2.2 p).1.numLeaves = N + 1 - completeSideMass C :=
      (congrArg (fun z : CompleteDecoration × FiniteTree => z.2.1.numLeaves)
        (Set.mem_singleton_iff.mp hPair)).trans (actual_recorded_child_size _ d hN C t hC).1
    let e := finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))
    let R : Set (Fin (N + 1)) :=
      {k | forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k)) = p.val}
    have hChildEq : (d.2.2 p) = t := congrArg Prod.snd (Set.mem_singleton_iff.mp hPair)
    have hSubset : R ⊆ Prod.mk d ⁻¹' recordedChildRootGood N A := by
      intro k hk
      exact (recordedChildRootGood_iff N A d k hN).2
        ⟨p, C, hC.trans (congrArg (fun u => Sum.inr (C,u)) hChildEq.symm), hBig, hA, hk⟩
    calc
      c ≤ uniformForestCycle N R := by
        rw [actual_uniform_forest_root_child_mass N d hN p, hChild]
        dsimp only [c]
        gcongr
        exact hA
      _ ≤ _ := measure_mono hSubset
  · simp [indicator_of_notMem hd]

private theorem recordedChildBudget_mass_tight :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ k : ℕ in atTop,
      1 - ε ≤ (finiteConditionedForestLaw (k + 2)).real (recordedChildBudget (k + 1) A) := by
  intro ε hε
  obtain ⟨A,hA⟩ := RawRootDecorationTV.original_recorded_large_child_size_tight ε hε
  refine ⟨A,?_⟩
  filter_upwards [hA] with k hk
  convert hk using 1
  rw [measureReal_def,measureReal_def]
  congr 1
  apply measure_congr
  have hSize : ∀ᵐ d ∂finiteConditionedForestLaw (k + 2), forestLeafCount d = k + 2 := by
    unfold finiteConditionedForestLaw
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_forestSize _)) _
  filter_upwards [hSize] with d hd
  apply propext
  constructor
  · rintro ⟨_,⟨⟨C,t⟩,hBudget,hC⟩⟩
    have hChild := actual_recorded_child_size _ d hd C t hC.symm
    exact ⟨C,t,hC.symm,hBudget,hChild.1,hChild.1 ▸ hChild.2⟩
  · rintro ⟨C,t,hC,hBudget,_,_⟩
    exact ⟨hd,⟨(C,t),hBudget,hC.symm⟩⟩

/-- The original forest and original physical - root rank jointly put
probability tending to one on the exact giant - child root with a tight
complete side budget. -/
theorem original_recorded_large_child_contains_physical_root :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ k : ℕ in atTop,
      1 - ε ≤ ((authorConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).real
        (recordedChildRootGood (k + 1) A) := by
  intro ε hε
  obtain ⟨A,hA⟩ := recordedChildBudget_mass_tight (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * (A : ℝ) / ε)
  refine ⟨A,?_⟩
  filter_upwards [hA,eventually_ge_atTop (max A K)] with k hk hLarge
  rw [actual_author_conditionedForestLaw]
  let μ := finiteConditionedForestLaw (k + 2)
  let ν := uniformForestCycle (k + 1)
  let := actual_uniformForestCycle_probability (k + 1)
  let : IsProbabilityMeasure ordinaryChildLaw :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ halfType.property
  let : IsProbabilityMeasure μ :=
    finiteConditionedForestLaw_probability _ NativeQ.raw_biased_mass_ne_zero
      NativeLawClosure.native_biased_mass_ne_top
      (NativeLawClosure.native_rootNormalizer_pos _ (by omega : 2 ≤ k + 2)).ne'
  have hEvent := recordedChildRootGood_mass_lower (k + 1) A
  have hTop : (μ.prod ν) (recordedChildRootGood (k + 1) A) ≠ ⊤ := measure_ne_top _ _
  have hProb := ENNReal.toReal_mono hTop hEvent
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hProb
  have hSizeA : A ≤ k + 2 := le_trans ((le_max_left A K).trans hLarge) (by omega)
  rw [Nat.cast_sub hSizeA,← div_eq_inv_mul,sub_div,div_self (by positivity)] at hProb
  let a : ℝ := (A : ℝ) / ((k + 2 : ℕ) : ℝ)
  let x := μ.real (recordedChildBudget (k + 1) A)
  have hX : x ≤ 1 := by
    change μ.real (recordedChildBudget (k + 1) A) ≤ 1
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ:=μ)))
  have hAN : 0 ≤ a := by dsimp [a]; positivity
  have hKA : (K : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast ((le_max_right A K).trans hLarge |>.trans (by omega : k ≤ k + 2))
  have hAS : a ≤ ε/2 := by
    have hPos : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hPos).2
    have h := (div_lt_iff₀ hε).1 (hK.trans_le hKA)
    linarith
  have hAX : a*x ≤ a := (mul_le_mul_of_nonneg_left hX hAN).trans_eq (mul_one a)
  have hLower : 1 - ε ≤ (1 - a)*x := by
    change 1 - ε/2 ≤ x at hk
    nlinarith only [hk,hAS,hAX]
  exact hLower.trans hProb

end WP.V5.Brownian.BC.FiniteForestCoding
