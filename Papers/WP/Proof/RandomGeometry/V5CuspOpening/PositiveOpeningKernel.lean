import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveTreeMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! Joint dependence of the actual positive BMZ angle and boundary
coordinate measure on the moving waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry

private theorem opening_simplex_family_measurable (k : ℕ) :
    MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 ∈ openingSimplexFree k p.1} := by
  have hPos : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j, 0 < p.2 j} := by
    have hEq : {p : ℝ × (Fin k → ℝ) | ∀ j, 0 < p.2 j} =
        ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 < p.2 j} := by ext p; simp
    rw [hEq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
  exact hPos.inter (measurableSet_lt
    (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_snd))
    (measurable_fst.div_const 2))

/-- The two moving simplex restrictions are the sections of one Borel
subset of the actual positive cell product. -/
private theorem measurable_higher_opening_cell_section (N k : ℕ) (s : Fin (k+2) → Shape)
    (A : Set (ℝ × HigherOpeningCoordinates N k s)) (hA : MeasurableSet A) :
    Measurable (fun L => higherOpeningCell N k s L (Prod.mk L ⁻¹' A)) := by
  let _ (i : Fin (k+2)) : SigmaFinite (cellMeasure 0 (s i)) := by
    rw [Common.Followup.cellMeasure_eq_strict]
    change SigmaFinite ((WP.V5.BC.angleVolume (s i)).restrict _)
    infer_instance
  let μ := Measure.pi (fun i => cellMeasure 0 (s i))
  let v : Measure (Fin (k+1) → ℝ) := volume
  let η : Measure (Equiv.Perm (Fin N)) := Measure.count.restrict (anchoredCuspPermutations N k s)
  let ν : Measure (HigherOpeningCoordinates N k s) := μ.prod ((v.prod v).prod η)
  let T (L : ℝ) : Set (HigherOpeningCoordinates N k s) :=
    univ ×ˢ ((openingSimplexFree (k+1) L ×ˢ openingSimplexFree (k+1) L) ×ˢ univ)
  have hRestrict (L : ℝ) : higherOpeningCell N k s L = ν.restrict (T L) := by
    symm
    dsimp only [ν,T]
    rw [←Measure.prod_restrict,Measure.restrict_univ,←Measure.prod_restrict,
      Measure.restrict_univ,←Measure.prod_restrict]
    simp only [higherOpeningCell,openingSimplexMeasure,Nat.succ_ne_zero,ite_false,μ,v,η]
  let f₁ := fun q : ℝ × HigherOpeningCoordinates N k s => (q.1,q.2.2.1.1)
  let f₂ := fun q : ℝ × HigherOpeningCoordinates N k s => (q.1,q.2.2.1.2)
  have h₁ : Measurable f₁ := measurable_fst.prodMk measurable_snd.snd.fst.fst
  have h₂ : Measurable f₂ := measurable_fst.prodMk measurable_snd.snd.fst.snd
  have hDom : MeasurableSet {q : ℝ × HigherOpeningCoordinates N k s | q ∈ A ∧ q.2 ∈ T q.1} := by
    have hEq : {q : ℝ × HigherOpeningCoordinates N k s | q ∈ A ∧ q.2 ∈ T q.1} =
        A ∩
          (f₁ ⁻¹' {p | p.2 ∈ openingSimplexFree (k+1) p.1} ∩
            f₂ ⁻¹' {p | p.2 ∈ openingSimplexFree (k+1) p.1}) := by
      ext q
      simp [T,f₁,f₂]
      tauto
    rw [hEq]
    exact hA.inter
      ((h₁ (opening_simplex_family_measurable _)).inter (h₂ (opening_simplex_family_measurable _)))
  have hEval := measurable_measure_prodMk_left (ν:=ν) hDom
  convert hEval using 1
  funext L
  have hA' : MeasurableSet (Prod.mk L ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
  rw [hRestrict,Measure.restrict_apply hA']
  rfl

/-- The literal higher-degree measure varies measurably with the waist,
including its countable shape and degree sum. -/
private theorem measurable_higher_opening_measure_section (N : ℕ)
    (A : Set (ℝ × HigherOpeningCode N)) (hA : MeasurableSet A) :
    Measurable (fun L => higherOpeningMeasure N L (Prod.mk L ⁻¹' A)) := by
  have hSection (L : ℝ) : MeasurableSet (Prod.mk L ⁻¹' A) :=
    (measurable_const.prodMk measurable_id) hA
  simp only [higherOpeningMeasure,Measure.sum_apply _ (hSection _)]
  apply Measurable.tsum
  intro k
  apply Measurable.tsum
  intro s
  by_cases hs : (∑ i, (s i).numLeaves) = N
  · simp only [ite_eq_left hs]
    let f : HigherOpeningCoordinates N k s → HigherOpeningCode N :=
      fun x => ⟨k,⟨s,x⟩⟩
    have hf : Measurable f :=
      (WP.V5.BC.measurable_sigma_inclusion k).comp (WP.V5.BC.measurable_sigma_inclusion s)
    change Measurable (fun L => ((higherOpeningCell N k s L).map f) (Prod.mk L ⁻¹' A))
    simp_rw [Measure.map_apply hf (hSection _)]
    exact measurable_higher_opening_cell_section N k s
      ((fun q : ℝ × HigherOpeningCoordinates N k s => (q.1,f q.2)) ⁻¹' A)
      ((measurable_fst.prodMk (hf.comp measurable_snd)) hA)
  · simp only [ite_eq_right hs]
    exact measurable_const

/-- The actual marked positive-cell law has jointly measurable evaluations
on the moving waist and its literal coordinates. -/
theorem measurable_positive_opening_measure_section (N : ℕ)
    (A : Set (ℝ × PositiveOpeningCode N)) (hA : MeasurableSet A) :
    Measurable (fun L => positiveOpeningMeasure N L (Prod.mk L ⁻¹' A)) := by
  have hSection (L : ℝ) : MeasurableSet (Prod.mk L ⁻¹' A) :=
    (measurable_const.prodMk measurable_id) hA
  let h : ℝ × (FiniteTree × Equiv.Perm (Fin N)) → ℝ × PositiveOpeningCode N :=
    fun q => (q.1,openingCodeInsertion N q.2)
  have hh : Measurable h :=
    measurable_fst.prodMk ((opening_code_insertion_measurable N).comp measurable_snd)
  let _ : IsFiniteMeasure (finiteCellSum N) := ⟨by
    rw [finiteCellSum_mass,←Common.legacy_treeCoefficient]
    exact WP.V5.BC.treeCoefficient_lt_top 0 N⟩
  let _ : IsFiniteMeasure (labelledCellSum N) := ⟨by
    unfold labelledCellSum
    rw [←univ_prod_univ,Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  have hLeaf : Measurable (fun L =>
      (labelledCellSum N) ((openingCodeInsertion N) ⁻¹' (Prod.mk L ⁻¹' A))) :=
    measurable_measure_prodMk_left (ν:=labelledCellSum N) (hh hA)
  have hHigher := measurable_higher_opening_measure_section N
    ((fun q : ℝ × HigherOpeningCode N => (q.1,Sum.inr q.2)) ⁻¹' A)
    ((measurable_fst.prodMk (measurable_inr.comp measurable_snd)) hA)
  simp only [positiveOpeningMeasure,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    opening_leaf_measure_eq_insert,
    Measure.map_apply measurable_inr (hSection _),
    Measure.map_apply (opening_code_insertion_measurable N) (hSection _)]
  exact (hLeaf.add hHigher).const_mul _

/-- The full coordinate law itself is a measure kernel in the waist. -/
theorem measurable_positive_opening_measure (N : ℕ) :
    Measurable (positiveOpeningMeasure N) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  exact measurable_positive_opening_measure_section N (Prod.snd ⁻¹' A) (measurable_snd hA)


/-- Any jointly Borel physical reading can use the moving waist in the
same law, without a separate pointwise choice of realizers. -/
theorem measurable_positive_opening_joint_map {Y : Type*} [MeasurableSpace Y] (N : ℕ)
    (readout : ℝ × PositiveOpeningCode N → Y) (hm : Measurable readout) :
    Measurable (fun L => (positiveOpeningMeasure N L).map (fun c => readout (L,c))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hRead (L : ℝ) : Measurable (fun c : PositiveOpeningCode N => readout (L,c)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.map_apply (hRead _) hA]
  exact measurable_positive_opening_measure_section N (readout ⁻¹' A) (hm hA)


/-- Restricting the actual positive coordinate law to its degree-one
branch recovers the original labelled law with its exact WP normalization. -/
theorem positive_opening_degree_one_measure (N : ℕ) (L : ℝ) :
    (positiveOpeningMeasure N L).restrict
        (range (Sum.inl : OpeningLeafCode N → PositiveOpeningCode N)) =
      labelledChartConstant N • Measure.map (openingCodeInsertion N) (labelledCellSum N) := by
  let S := range (Sum.inl : OpeningLeafCode N → PositiveOpeningCode N)
  have hS : MeasurableSet S := measurableSet_range_inl
  ext A hA
  have hLeft : (openingCodeInsertion N) ⁻¹' (A ∩ S) =
      (openingCodeInsertion N) ⁻¹' A := by
    ext x
    simp [openingCodeInsertion,S]
  have hRight : (Sum.inr : HigherOpeningCode N → PositiveOpeningCode N) ⁻¹' (A ∩ S) = ∅ := by
    ext x
    simp [S]
  rw [Measure.restrict_apply hA]
  change positiveOpeningMeasure N L (A ∩ S) =
    (labelledChartConstant N • Measure.map (openingCodeInsertion N) (labelledCellSum N)) A
  simp only [positiveOpeningMeasure,opening_leaf_measure_eq_insert,Measure.smul_apply,
    Measure.add_apply,Measure.map_apply (opening_code_insertion_measurable N) (hA.inter hS),
    Measure.map_apply (opening_code_insertion_measurable N) hA,
    Measure.map_apply measurable_inr (hA.inter hS),hLeft,hRight,measure_empty,add_zero]

section OriginalWP

universe u v w

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
  {F : ClassicalFiniteGeometrySource}

/-- Across a moving waist window, the degree-one part of (O.1) uses the
very same original old WP surface at every length and the literal
zero-dimensional labels. This uses the unnormalized old WP measure
and the exact normalization of the new BMZ coordinate measure. -/
theorem original_wp_degree_one_joint_code_window
    (D : ClassicalFiniteWPDictionary B N hs W F) (τ : Measure ℝ)
    (A : Set (ℝ × PositiveOpeningCode N)) (hA : MeasurableSet A) :
    (∫⁻ L, ((positiveOpeningMeasure N L).restrict
        (range (Sum.inl : OpeningLeafCode N → PositiveOpeningCode N))) (Prod.mk L ⁻¹' A) ∂τ) =
      Measure.map
        (fun p : ℝ × G.Moduli 0 (N+2) (fun _ => 0) => (p.1,openingCodeInsertion N (D.encode p.2)))
        (τ.prod (G.wpMeasure 0 (N+2) (fun _ => 0))) A := by
  let μ := G.wpMeasure 0 (N+2) (fun _ => 0)
  let _ : IsFiniteMeasure μ :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume 0 (N+2) (fun _ => 0) hs (by simp))⟩
  let i := openingCodeInsertion N
  let f := fun p : ℝ × G.Moduli 0 (N+2) (fun _ => 0) => (p.1,i (D.encode p.2))
  have hi : Measurable i := opening_code_insertion_measurable N
  have hef : Measurable (i ∘ D.encode) := hi.comp D.measurable_encode
  have hf : Measurable f := measurable_fst.prodMk (hef.comp measurable_snd)
  have hMap : Measure.map (i ∘ D.encode) μ =
      labelledChartConstant N • Measure.map i (labelledCellSum N) := by
    rw [←Measure.map_map hi D.measurable_encode,D.labelled_pushforward,
      Measure.map_smul _ hi.aemeasurable]
  change _ = Measure.map f (τ.prod μ) A
  rw [Measure.map_apply hf hA,Measure.prod_apply (hf hA)]
  apply lintegral_congr
  intro L
  have hSec : MeasurableSet (Prod.mk L ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
  rw [positive_opening_degree_one_measure N L,←hMap,Measure.map_apply hef hSec]
  rfl

end OriginalWP

end WP.V5.CuspOpening
