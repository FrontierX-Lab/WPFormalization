import Papers.WP.Proof.Critical.OriginalComplex.Whole

/-! Pointwise recording domination in the proof of I.3. Both cut families
use the original marked WP cut counts and fixed physical windows. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.OriginalComplex

open MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical WP.Critical.ShortConfiguration
open WP.V5.Stage1.NonsimpleArea
open scoped ENNReal

open Set

private theorem finite_cut_length_window
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n k : ℕ} (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (I : Type*) [Finite I] (o : I → T.Orbit g n k) :
    Finite (Σ j : I, {γ : Fin k → H.Primitive g n X // T.orbitMem (o j) X γ ∧
      (fun i => H.length (γ i)) ∈ cutLengthBox k L}) := by
  classical
  let f (j : I) (γ : {γ : Fin k → H.Primitive g n X // T.orbitMem (o j) X γ ∧
      (fun i => H.length (γ i)) ∈ cutLengthBox k L}) : I × (Fin k → H.shortPrimitive X L) :=
    (j, fun i => ⟨γ.val i,(H.mem_shortPrimitive X L _).mpr (γ.property.2.2 i)⟩)
  refine Finite.of_injective (fun p => f p.1 p.2) ?_
  rintro ⟨a,γ⟩ ⟨b,δ⟩ hab
  have h : a = b := congrArg Prod.fst hab
  subst b
  have htuples : γ = δ := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd hab) i)
  rw [htuples]

/-- The full literal bounded marked cut count is finite on each original
surface. This includes every cut admitted by the window, whether or not
it is in the image of a selected recording map. -/
theorem bounded_complex_cut_family_count_finite
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (K : ℕ) (L : ℝ) :
    boundedComplexCutFamilyCount T K L X ≠ ⊤ := by
  classical
  unfold boundedComplexCutFamilyCount
  apply ENNReal.sum_ne_top.mpr
  intro k _
  let : Finite (BadCutWindowIndex T (t := k) L X) :=
    finite_cut_length_window T X L (BadCutOrbitIndex T g n k) (fun j => j.2.2.2.val.val)
  let : Finite (MarkedCutWindowIndex T (t := k) L X) :=
    finite_cut_length_window T X L (MarkedCutOrbitIndex T g n k) (fun j => j.2.2.2.val.val)
  let : Fintype (BadCutWindowIndex T (t := k) L X) := Fintype.ofFinite _
  let : Fintype (MarkedCutWindowIndex T (t := k) L X) := Fintype.ofFinite _
  rw [← badCutWindowIndex_tsum_one_eq T L X, ← markedCutWindowIndex_tsum_one_eq T L X,
    tsum_fintype, tsum_fintype]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.one_ne_top),
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.one_ne_top)⟩

/-- The actual ordered cut windows with the complete vertex-side masks
form a finite pool at fixed edge number and length on each original
surface. -/
theorem actual_masked_recording_pool_finite
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (K : ℕ) (L : ℝ) :
    Finite (CutMaskedRecordingIndex T K L X) := by
  by_contra h
  let : Infinite (CutMaskedRecordingIndex T K L X) := not_finite_iff_infinite.mp h
  have hBound := cut_masked_recording_tsum_one_le T K L X
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hBound
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (bounded_complex_cut_family_count_finite T X K L) (top_le_iff.mp hBound)

/-- On every original surface above the fixed genus threshold, both bad
configuration counts are dominated by their finite marked cut families.
The multiplicities and both physical cutoffs depend only on `r,L`. -/
theorem original_critical_recording_domination
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) :
    let K := OriginalIntersections.cutCap r L
    let C := OriginalIntersections.eulerCap r L
    let D := OriginalIntersections.multiplicity r L
    let K₁ := singleRecordingEdgeCap L
    let C₁ := singleRecordingEulerCap L
    let D₁ := singleRecordingMultiplicity L
    ∀ g n : ℕ,
      Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        (D : ℝ≥0∞) * boundedComplexCutFamilyCount T K (3 * (r : ℝ) * L) X) ∧
      Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        (D₁ : ℝ≥0∞) * boundedComplexCutFamilyCount T K₁ (2 * L) X) ∧
      (∀ X : G.Moduli g n (fun _ => 0),
        Finite (CutMaskedRecordingIndex T K (3 * (r : ℝ) * L) X) ∧
        Finite (CutMaskedRecordingIndex T K₁ (2 * L) X)) ∧
      (max (K + Nat.ceil C + 3) (K₁ + Nat.ceil C₁ + 3) ≤ g →
        ∀ X : G.Moduli g n (fun _ => 0),
          allShortIntersectingSimpleTupleCount T X r L ≤
            (D : ℝ≥0∞) * boundedComplexCutFamilyCount T K (3 * (r : ℝ) * L) X ∧
          nonFillingPantsCount A X L ≤
            (D₁ : ℝ≥0∞) * boundedComplexCutFamilyCount T K₁ (2 * L) X) := by
  dsimp only
  intro g n
  refine ⟨measurable_const.mul (boundedComplexCutFamilyCount_measurable T MI _ _),
    nonsimpleCutMajorant_measurable T MI L, ?_, ?_⟩
  · exact fun X => ⟨actual_masked_recording_pool_finite T X _ _,
      actual_masked_recording_pool_finite T X _ _⟩
  intro hg X
  have hTuple := (le_max_left _ _).trans hg
  have hSingle : singleRecordingEdgeCap L + Nat.ceil (singleRecordingEulerCap L) + 3 ≤ g :=
    (le_max_right _ _).trans hg
  have hStable : WP.Stable g n := by unfold WP.Stable; omega
  refine ⟨OriginalIntersections.count_le_majorant A T AC Cuts
    WP.Geometry.Classical.bordered_geodesic_classics X r L hTuple, ?_⟩
  exact (nonFillingPantsCount_le_nonsimpleNonPantsCount A T AC
    (originalSingleCurvePieces A T AC) (originalSingleCurveFullFilling A T AC) hStable X L).trans
      (nonsimpleNonPantsCount_le_actual_cut_majorant A T AC X
        (originalSingleCurvePieces A T AC) hStable L Cuts
        (original_companions A T AC Cuts) hSingle)

end WP.V5.Stage1.OriginalComplex
