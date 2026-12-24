import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPMeasuredShapeChart
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledShapeCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPLabelledReconstruction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledCoverage
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCOneLeafWPLaw

/-! Original strict measured shape charts, with their actual cusp
permutations and full-measure coverage, solve the frozen finite WP dictionary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H₀}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

set_option maxHeartbeats 1200000 in
-- One chart carries a measure on the same exact strict shape subtype as its labelled code.
/-- Each original labelled strict shape is a literal measured chart in
the original WP source, with its exact cubic volume factor. -/
theorem exists_actual_finite_wp_measured_labelled_shape (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (hN : 2 ≤ N) (i : ActualFiniteWPLabelledShape N) :
    ∃ chart : ActualFiniteWPStrictShapeCell i → G.Moduli 0 (N + 2) (fun _ => 0),
      MeasurableEmbedding chart ∧
      (∀ x : ActualFiniteWPStrictShapeCell i, ActualFiniteWPLabelledCodeGeometry W
        actualFiniteWPNormalizedGeometrySource (chart x)
          ⟨⟨⟨i.1.val,x.val⟩,x.property⟩,i.1.property⟩ i.2) ∧
      (G.wpMeasure 0 (N + 2) (fun _ => 0)).restrict (range chart) =
        (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map chart := by
  classical
  rcases i with ⟨⟨s,hSize⟩,p⟩
  subst N
  let U := {y : Coordinates s | StrictAdmissible 0 s y}
  have hU : IsOpen U := isOpen_actual_finite_shape_strict s
  let i : ActualFiniteWPLabelledShape s.numLeaves := (⟨s,rfl⟩,p)
  by_cases hE : Nonempty U
  · obtain ⟨⟨x,hx⟩⟩ := hE
    obtain ⟨φ,hφM,hφI,hφImg,hGeo,hMeasure⟩ :=
      exists_actual_finite_wp_measured_shape_chart s W hN p x hx
    let chart : U → G.Moduli 0 (s.numLeaves + 2) (fun _ => 0) := φ ∘ Subtype.val
    let _ : PolishSpace U := hU.polishSpace
    let _ : MeasurableSpace.CountablySeparated (UnmarkedClass W.referencePeripheral) :=
      countablySeparated_unmarked_of_charts W.referencePeripheral W.markingAction W.fn W.moduli
        W.charts
    have hm : Measurable chart := hφM.comp measurable_subtype_coe
    have hi : Function.Injective chart := fun x y he => Subtype.ext (hφI x.property y.property he)
    have hemb : MeasurableEmbedding (W.moduli.symm ∘ chart) :=
      (W.moduli.symm.measurable.comp hm).measurableEmbedding (W.moduli.symm.injective.comp hi)
    have hBack : (W.moduli : UnmarkedClass W.referencePeripheral → _) ∘ (W.moduli.symm ∘ chart) =
        chart := funext fun y => W.moduli.apply_symm_apply (chart y)
    refine ⟨chart,hBack ▸ W.moduli.measurableEmbedding.comp hemb,fun y => hGeo y.val y.property,?_⟩
    have hRange : range chart = φ '' U := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z.val,z.property,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,hz⟩,rfl⟩
    let c : ℝ≥0∞ := (2 : ℝ≥0∞)^s.numNodes
    have hC : labelledChartConstant s.numLeaves = c := by
      rw [labelledChartConstant,BinaryTree.numLeaves_eq_numNodes_succ,Nat.add_sub_cancel]
    have hh := congrArg (fun m : Measure (G.Moduli 0 (s.numLeaves + 2) (fun _ => 0)) =>
      c • m) hMeasure
    have hCancel : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp [c]) (by simp [c])
    rw [smul_smul,hCancel,one_smul] at hh
    change _ = (labelledChartConstant s.numLeaves •
      actualFiniteWPStrictShapeCellMeasure i).map chart
    rw [hRange,hC,Measure.map_smul c hm.aemeasurable,←hh]
    change _ = c • (actualFiniteWPStrictShapeCellMeasure i).map (φ ∘ Subtype.val)
    rw [←Measure.map_map hφM measurable_subtype_coe]
    have hEq := actual_finite_wp_strict_shape_cell_map i
    exact congrArg (fun M => c • M.map φ) hEq.symm
  · let _ : IsEmpty U := not_nonempty_iff.mp hE
    let _ : IsEmpty (ActualFiniteWPStrictShapeCell i) := by
      change IsEmpty U
      exact not_nonempty_iff.mp hE
    let chart : ActualFiniteWPStrictShapeCell i → G.Moduli 0 (s.numLeaves + 2) (fun _ => 0) :=
      fun _ => W.q (W.charts.centre 0)
    have hemb : MeasurableEmbedding chart := by
      refine ⟨fun a => isEmptyElim a,measurable_const,fun V _ => ?_⟩
      have hV : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a => isEmptyElim a
      simp [hV]
    refine ⟨chart,hemb,fun a => ?_,?_⟩
    · exact (not_nonempty_iff.mp hE).false a |>.elim
    have hRange : range chart = ∅ := Set.range_eq_empty chart
    rw [hRange,Measure.restrict_empty]
    have h0 : actualFiniteWPStrictShapeCellMeasure i = 0 := Subsingleton.elim _ _
    change _ = (labelledChartConstant s.numLeaves •
      actualFiniteWPStrictShapeCellMeasure i).map chart
    rw [h0,smul_zero,Measure.map_zero]

set_option maxHeartbeats 1200000 in
-- The actual labelled chart family uses the frozen code/types throughout the final countable sum.
/-- The exact original WP pushforward holds for the normalized original
finite geometry and the literal nonroot cusp permutations. -/
theorem exists_actual_finite_wp_dictionary (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (hN : 2 ≤ N) :
    Nonempty (ClassicalFiniteWPDictionary B N hs W actualFiniteWPNormalizedGeometrySource) := by
  classical
  have hChart (i : ActualFiniteWPLabelledShape N) :=
    exists_actual_finite_wp_measured_labelled_shape W hN i
  choose chart hEmb hGeom hMeasure using hChart
  let μ (i : ActualFiniteWPLabelledShape N) :=
    labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i
  apply exists_actual_finite_wp_dictionary_of_labelled_cover W
    actualFiniteWPNormalizedGeometrySource hN chart actualFiniteWPLabelledShapeCode μ hEmb
    measurable_actual_finite_wp_labelled_shape_code
  · intro i j hne
    apply disjoint_left.mpr
    rintro z ⟨a,rfl⟩ ⟨b,hEq⟩
    have hShape : j.1.val = i.1.val :=
      congrArg (fun q : FiniteTree × Equiv.Perm (Fin N) => q.1.1) hEq
    have hPerm : j.2 = i.2 := congrArg (fun q : FiniteTree × Equiv.Perm (Fin N) => q.2) hEq
    exact hne (Prod.ext (Subtype.ext hShape.symm) hPerm.symm)
  · intro i x
    exact ⟨⟨⟨⟨i.1.val,x.val⟩,x.property⟩,i.1.property⟩,rfl,hGeom i x⟩
  · filter_upwards [actual_wp_ae_has_original_labelled_finite_BC_code_of_realization W
      (by omega) actualFiniteWPNormalizedGeometrySource] with X hX
    obtain ⟨t,p,hT⟩ := hX
    let i : ActualFiniteWPLabelledShape N := (⟨t.val.val.1,t.property⟩,p)
    let y : ActualFiniteWPStrictShapeCell i := ⟨t.val.val.2,t.val.property⟩
    have hSame : chart i y = X := by
      apply actual_finite_wp_points_eq_of_shared_labelled_code W
        actualFiniteWPNormalizedGeometrySource (chart i y) X t p _ hT
      exact hGeom i y
    exact mem_iUnion.mpr ⟨i,y,hSame⟩
  · exact hMeasure
  · have hSum := actual_finite_wp_labelled_shape_measure_sum N
    rw [←hSum]
    ext S hS
    simp_rw [μ,Measure.map_smul _ (measurable_actual_finite_wp_labelled_shape_code _).aemeasurable,
      Measure.sum_apply _ hS,Measure.smul_apply,smul_eq_mul,ENNReal.tsum_mul_left]
    rw [Measure.sum_apply _ hS]

/-- Every stable punctured sphere has its original finite BC dictionary,
including the one-leaf trinion. -/
def actualFiniteWPDictionary (W : ClassicalWPTypeSource B 0 (N + 2) hs) :
    ClassicalFiniteWPDictionary B N hs W actualFiniteWPNormalizedGeometrySource := by
  by_cases hN : 2 ≤ N
  · exact Classical.choice (exists_actual_finite_wp_dictionary W hN)
  · have hStable := hs
    unfold WP.Stable at hStable
    have hOne : N = 1 := by omega
    subst N
    exact actualClassicalBCOneLeafWPDictionary actualFiniteWPNormalizedGeometrySource W

/-- The original WP probability has exactly the original fixed-size angle-zero law. -/
theorem actual_finite_wp_angle_zero_probability (W : ClassicalWPTypeSource B 0 (N + 2) hs) :
    (wpProbability G 0 (N + 2)).map (fun X => ((actualFiniteWPDictionary W).encode X).1) =
      fixedSizeTreeMeasure 0 N := (actualFiniteWPDictionary W).normalized_tree_law

end WP.V5.Brownian.BC.FiniteForestGeometry
