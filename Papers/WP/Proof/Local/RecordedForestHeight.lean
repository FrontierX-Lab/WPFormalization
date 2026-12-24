import Papers.WP.Proof.Local.RecordedRankProbability
import Papers.WP.Proof.Local.RecordedRankLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProxyFromWeakCodingLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Pass from the half-type height law to the original angle-zero height
law. We use the original joint code, with the root selected among all leaves. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def continuousPhase : ProbabilityMeasure I := ⟨volume,inferInstance⟩

def strictHeightLaw (k : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map
    (fun t => finiteNormalizedContourHeight t.val)

def recodedHeightLaw (k : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  (continuousPhase.prod (markedForest k)).map (recodedForestHeight k)

theorem strictHeightLaw_map (k : ℕ) :
    (strictHeightLaw k : Measure C(I, ℝ)) =
      ((finiteConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))).map
        (forestHeight k) := by
  rw [forestHeight_law,← strictFiniteBCTreeLaw_map_val _ (Nat.succ_pos k),
    Measure.map_map measurable_finiteNormalizedContourHeight measurable_subtype_coe]
  rfl

def budgetHeights (k A : ℕ) (K : Set C(I, ℝ)) : Set FiniteForestSeed :=
  portBudget (k + 1) A ∩ recordedHeight k ⁻¹' K

theorem measurable_budgetHeights (k A : ℕ) {K : Set C(I, ℝ)} (hK : IsCompact K) :
    MeasurableSet (budgetHeights k A K) :=
  (measurableSet_portBudget _ _).inter ((measurable_recordedHeight k) hK.measurableSet)

private theorem path_sf {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    SFinite P.toMeasure := inferInstance

private theorem marked_sf (k : ℕ) : SFinite (finiteConditionedForestLaw (k + 2)) :=
  path_sf (markedForest k)

theorem portion_bound (K : Set C(I, ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε)
    (A : ℕ) (X Y : Set C(I, ℝ)) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXY : ∀ x ∈ X, ∀ y, dist y x < ε → y ∈ Y) :
    ∀ᶠ k in atTop, retainedFraction (k + 1) A *
      ((volume : Measure I).prod (finiteConditionedForestLaw (k + 2)))
        (recodedForestHeight k ⁻¹' X ∩ univ ×ˢ budgetHeights k A K) ≤
        (strictHeightLaw k : Measure C(I, ℝ)) Y := by
  filter_upwards [port_comparison K hK ε hε A] with k hk
  let := markedForest_prob k
  let := marked_sf k
  let := cycle_probability (k + 1)
  have hE := ((measurable_recodedForestHeight k) hX).inter
    (MeasurableSet.univ.prod (measurable_budgetHeights k A hK))
  have hn : retainedFraction (k + 1) A ≠ ∞ := by
    unfold retainedFraction
    finiteness
  rw [strictHeightLaw_map,Measure.map_apply (measurable_forestHeight k) hY,
    Measure.prod_apply ((measurable_forestHeight k) hY),Measure.prod_apply_symm hE,
    ← lintegral_const_mul' _ _ hn]
  apply lintegral_mono_ae
  filter_upwards [actual_finiteConditionedForestLaw_ae_support (k + 2),ae_all_roots k]
    with d hs hr
  by_cases hd : d ∈ budgetHeights k A K
  · exact le_trans (mul_le_mul_right (measure_mono (fun _ hx => hx.1)) _)
      (hk d hd.1 hd.2 hs hr X Y hXY)
  · have hh : (fun x : I => (x,d)) ⁻¹' (recodedForestHeight k ⁻¹' X ∩
        univ ×ˢ budgetHeights k A K) = ∅ := by
      ext u
      exact iff_false_intro (fun h => hd h.2.2)
    rw [hh,measure_empty,mul_zero]
    exact bot_le

private theorem portion_error {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : Set α) (X G : Set β) (hY : MeasurableSet Y) (hX : MeasurableSet X)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ≥0∞) (hc : 1 - ε ≤ c.toReal)
    (hG : Q.real Gᶜ ≤ 2 * ε) (h : c * Q (X ∩ G) ≤ P Y) :
    P.real Yᶜ ≤ Q.real Xᶜ + 3 * ε := by
  have hw := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul] at hw
  change c.toReal * Q.real (X ∩ G) ≤ P.real Y at hw
  have ht : Q.real X ≤ Q.real (X ∩ G) + Q.real Gᶜ :=
    (measureReal_mono (show X ⊆ X ∩ G ∪ Gᶜ by grind)).trans (measureReal_union_le _ _)
  have hlow := (mul_le_mul_of_nonneg_right hc measureReal_nonneg).trans hw
  have hhigh := mul_le_mul_of_nonneg_left
    (show Q.real (X ∩ G) ≤ 1 from measureReal_le_one) hε.le
  rw [measureReal_compl hY,measureReal_compl hX]
  have hP : P.real univ = 1 := by simp [measureReal_def]
  have hQ : Q.real univ = 1 := by simp [measureReal_def]
  linarith only [hlow,hhigh,ht,hG,hP,hQ]

theorem fraction_limit (A : ℕ) :
    Tendsto (fun k : ℕ => (retainedFraction (k + 1) A).toReal) atTop (𝓝 1) := by
  have hN : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hL : Tendsto (fun k : ℕ => 1 - (A : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := (A : ℝ)) hN)
  apply hL.congr'
  filter_upwards [eventually_ge_atTop A] with k hk
  rw [retainedFraction,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,Nat.cast_sub (by omega),← div_eq_inv_mul,sub_div,
    div_self (by positivity)]

theorem budget_tight (h : Tendsto childHeights atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale))) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set C(I, ℝ), IsCompact K ∧ ∃ A : ℕ, ∀ᶠ k in atTop,
      (finiteConditionedForestLaw (k + 2)).real (budgetHeights k A K)ᶜ ≤ 2 * ε := by
  have ht := isTightMeasureSet_of_isCompact_closure h.isCompact_insert_range.closure
  obtain ⟨K,hK,hc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨A,hA⟩ := portBudget_mass_tight ε hε
  refine ⟨K,hK,A,?_⟩
  filter_upwards [hA] with k hk
  have hl := hc (childHeights k : Measure C(I, ℝ))
    ⟨childHeights k,mem_insert_of_mem _ (mem_range_self k),rfl⟩
  rw [childHeights_map,Measure.map_apply (measurable_recordedHeight k)
    hK.measurableSet.compl] at hl
  let P := finiteConditionedForestLaw (k + 2)
  let : IsProbabilityMeasure P := markedForest_prob k
  have hy : P.real (recordedHeight k ⁻¹' K)ᶜ ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hε.le)
  have ha : P.real (portBudget (k + 1) A)ᶜ ≤ ε := by
    rw [measureReal_compl (measurableSet_portBudget _ _)]
    have hp : P.real univ = 1 := by simp [measureReal_def]
    change 1 - ε ≤ P.real _ at hk
    linarith
  rw [budgetHeights,compl_inter]
  exact (measureReal_union_le (μ := P) _ _).trans (by linarith only [ha,hy])

private theorem recodedOnForest (k : ℕ) :
    (recodedHeightLaw k : Measure C(I, ℝ)) =
      ((volume : Measure I).prod (finiteConditionedForestLaw (k + 2))).map
        (recodedForestHeight k) := rfl

private theorem prodProbability (k : ℕ) :
    IsProbabilityMeasure ((volume : Measure I).prod (finiteConditionedForestLaw (k + 2))) :=
  show IsProbabilityMeasure (continuousPhase.prod (markedForest k)).toMeasure from inferInstance

/-- Weak convergence of the unmarked angle-zero height law, from the
fixed-leaf half-type height limit on its original scale. -/
theorem strictHeight_from_half
    (h : Tendsto (leafProbability finiteNormalizedContourHeight) atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale))) :
    Tendsto strictHeightLaw atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)) := by
  have hl : Tendsto recodedHeightLaw atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)) :=
    markedForest_recode continuousPhase h
  have hc := markedRead_tendsto _ measurable_finiteNormalizedContourHeight 0 _ h
  apply transfer_closed_bounds _ _ _ hl
  intro F hF ε hε
  obtain ⟨K,hK,A,hA⟩ := budget_tight hc ε hε
  let D := cthickening ε F
  have hD : IsClosed D := isClosed_cthickening
  have hXY : ∀ x ∈ Dᶜ, ∀ y, dist y x < ε → y ∈ Fᶜ := by
    intro x hx y hy hyF
    exact hx (mem_cthickening_of_dist_le x y ε F hyF ((dist_comm _ _).trans_lt hy).le)
  filter_upwards [portion_bound K hK ε hε A Dᶜ Fᶜ hD.measurableSet.compl
    hF.measurableSet.compl hXY,hA,
    (fraction_limit A).eventually_const_lt (sub_lt_self 1 hε)] with k hk ha hfrac
  let := marked_sf k
  let := prodProbability k
  let P := (volume : Measure I).prod (finiteConditionedForestLaw (k + 2))
  have hg : P.real (univ ×ˢ budgetHeights k A K)ᶜ ≤ 2 * ε := by
    rw [show (univ ×ˢ budgetHeights k A K : Set (I × FiniteForestSeed))ᶜ =
        univ ×ˢ (budgetHeights k A K)ᶜ by ext; simp]
    dsimp only [P]
    rw [measureReal_prod_prod,show (volume : Measure I).real univ = 1 by
      simp [measureReal_def],one_mul]
    exact ha
  have hh := portion_error (strictHeightLaw k : Measure C(I, ℝ)) P
    Fᶜ (recodedForestHeight k ⁻¹' Dᶜ) _ hF.measurableSet.compl
      ((measurable_recodedForestHeight k) hD.measurableSet.compl)
      ε hε _ hfrac.le hg hk
  rw [compl_compl,preimage_compl,compl_compl] at hh
  rw [recodedOnForest,measureReal_def,measureReal_def,
    Measure.map_apply (measurable_recodedForestHeight k) hD.measurableSet]
  exact hh

end WP.V5.Brownian.BC.FiniteForestCoding
