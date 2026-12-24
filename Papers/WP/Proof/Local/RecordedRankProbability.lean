import Papers.WP.Proof.Local.RecordedRankTransfer

/-! Integrate the retained rank estimate on the genuine, conditioned
forest. The small discarded mass is paid only once, before taking limits. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry
open Common.Followup
local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def forestHeight (k : ℕ) (z : FiniteForestSeed × Fin (k + 2)) : C(I, ℝ) :=
  finiteNormalizedContourHeight (forestRerootTree z.1 z.2.val)

theorem forestHeight_readout (k : ℕ) : forestHeight k =
    (finiteNormalizedContourHeight ∘ forgetMark) ∘ (Prod.fst ∘ cyclicForestReadout (k + 1)) := by
  funext z
  exact congrArg finiteNormalizedContourHeight (forestRerootTree_underlying z.1 z.2.val).symm

theorem measurable_forestHeight (k : ℕ) : Measurable (forestHeight k) := by
  rw [forestHeight_readout]
  exact (measurable_finiteNormalizedContourHeight.comp measurable_forgetMark).comp
    (measurable_cyclicForestReadout _).fst

theorem physicalMarkLaw (k : ℕ) :
    ((finiteConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).map
      (Prod.fst ∘ cyclicForestReadout (k + 1)) = markedCodeLaw 0 (k + 1) := by
  rw [← actual_author_conditionedForestLaw,
    ← Measure.map_map measurable_fst (measurable_cyclicForestReadout _)]
  exact finiteAnySideCandidateJoint_first_marginal (k + 1) (by omega)

theorem forestHeight_law (k : ℕ) :
    ((finiteConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).map
      (forestHeight k) = (fixedSizeTreeMeasure 0 (k + 1)).map finiteNormalizedContourHeight := by
  rw [forestHeight_readout,← Measure.map_map
    (measurable_finiteNormalizedContourHeight.comp measurable_forgetMark)
      (measurable_fst.comp (measurable_cyclicForestReadout (k + 1))),physicalMarkLaw,
    ← Measure.map_map measurable_finiteNormalizedContourHeight measurable_forgetMark,
    markedCodeLaw_forget]

theorem ae_all_roots (k : ℕ) :
    ∀ᵐ d ∂finiteConditionedForestLaw (k + 2), ∀ j : Fin (k + 2),
      noRightCubicAngles (forestRerootTree d j.val) := by
  have hA := markedCodeLaw_ae_noRightCubicAngles (k + 1)
  rw [← physicalMarkLaw] at hA
  have hB := (ae_map_iff (measurable_cyclicForestReadout (k + 1)).fst.aemeasurable
    (measurable_forgetMark measurableSet_noRightCubicAngles)).mp hA
  let := cycle_probability (k + 1)
  filter_upwards [Measure.ae_ae_of_ae_prod hB] with d hd
  intro j
  rw [← forestRerootTree_underlying]
  exact ae_iff_of_countable.mp hd j (by
    rw [uniformForestCycle,Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
    exact ENNReal.inv_ne_zero.mpr (by finiteness))

def portBudget (N A : ℕ) : Set FiniteForestSeed :=
  {d | forestLeafCount d = N + 1} ∩ jointCode (N + 1) ⁻¹'
    (Sum.inr '' {x : CompleteDecoration × FiniteTree | completeSideMass x.1 ≤ A})

theorem measurableSet_portBudget (N A : ℕ) :
    MeasurableSet (portBudget N A) :=
  (measurableSet_forestSize _).inter ((measurable_jointCode _)
    ((measurableSet_le (measurable_completeSideMass.comp measurable_fst)
      measurable_const).inr_image))

theorem portBudget_mass_tight :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ k : ℕ in atTop,
      1 - ε ≤ (finiteConditionedForestLaw (k + 2)).real (portBudget (k + 1) A) := by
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
    exact ⟨hd,⟨(C, t),hBudget,hC.symm⟩⟩

def recodedForestHeight (k : ℕ) (z : I × FiniteForestSeed) : C(I, ℝ) :=
  physicalReroot z.1 (recordedHeight k z.2)

theorem measurable_recodedForestHeight (k : ℕ) : Measurable (recodedForestHeight k) := by
  let g (z : I × FiniteForestSeed) := (z.1, recordedHeight k z.2)
  have hg : Measurable g :=
    measurable_fst.prodMk ((measurable_recordedHeight k).comp measurable_snd)
  let f (z : I × C(I, ℝ)) := physicalReroot z.1 z.2
  have hf : Measurable f := measurable_physicalReroot
  rw [show recodedForestHeight k = f ∘ g from rfl]
  exact hf.comp hg

theorem port_comparison (K : Set C(I, ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (d : FiniteForestSeed), d ∈ portBudget (k + 1) A →
      recordedHeight k d ∈ K → ForestCellSupport d →
      (∀ j : Fin (k + 2), noRightCubicAngles (forestRerootTree d j.val)) →
      ∀ X Y : Set C(I, ℝ), (∀ x ∈ X, ∀ y, dist y x < ε → y ∈ Y) →
      retainedFraction (k + 1) A * volume {u : I | recodedForestHeight k (u, d) ∈ X} ≤
        uniformForestCycle (k + 1) {j | forestHeight k (d, j) ∈ Y} := by
  obtain ⟨M,hM⟩ := planar_leaf_uniform K hK (ε/2) (half_pos hε)
  have hN : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hS := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 hN)
  have hL : Tendsto (fun k : ℕ => (8 * (A : ℝ) + 4) /
      Real.sqrt (((k+1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hS).const_mul (8 * (A : ℝ) + 4)
  filter_upwards [hL.eventually_lt_const (half_pos hε),eventually_ge_atTop (2*M+2)]
    with k hk hlarge
  rintro d ⟨hd,⟨⟨C,t⟩,hA,hC⟩⟩ hT hs hr X Y hXY
  have he : jointCode (k + 2) d = Sum.inr (C,t) := hC.symm
  have hmem : jointCode (k + 2) d ∈ (Sum.inr : _ → JointCemetery) '' {(C,t)} :=
    ⟨(C,t),rfl,hC⟩
  obtain ⟨p,hBig,hPair⟩ := (jointCode_live_iff (k + 2) d hd {(C,t)}).mp hmem
  have hChild : d.2.2 p = t := congrArg Prod.snd (Set.mem_singleton_iff.mp hPair)
  subst t
  have hRead : recordedHeight k d = finiteNormalizedContourHeight (d.2.2 p) := by
    rw [recordedHeight,he]
    rfl
  rw [hRead] at hT
  apply retained_rank_lower (k + 1) A d hd p C he hBig (by omega) hA hs hr
  intro u hu i hi y hy
  change physicalReroot u (recordedHeight k d) ∈ X at hu
  rw [hRead] at hu
  apply hXY _ hu
  have hb := hM (d.2.2 p) (by omega) hT i u hi
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (hy.trans_lt hk) hb).trans_le ?_)
  linarith

end WP.V5.Brownian.BC.FiniteForestCoding
