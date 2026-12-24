import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningInvariantRejection
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedLabelledScreen

/-! The exact joint Borel rejection cover on the same original cut law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.CuspOpening

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  {n : ℕ} (D : MulticurveCutData n 1) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

private theorem measurable_cut_length_face_for_opening (c : Fin D.components) :
    Measurable (fun x : PositiveLengths 1 => cutLengthFace D x c) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : PositiveLengths 1 => D.boundaryLengths x.val c i)
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (D.Boundary c)).surjective i
  cases j with
  | inl j =>
    simp only [MulticurveCutData.boundaryLengths,Equiv.symm_apply_apply]
    exact measurable_const
  | inr j =>
    simp only [MulticurveCutData.boundaryLengths,Equiv.symm_apply_apply]
    exact (measurable_pi_apply j.val.1).comp measurable_subtype_coe

private def originalCutChildWPKernel (c : Fin D.components) :
    ProbabilityTheory.Kernel (PositiveLengths 1) (PieceTotal W0 D st c) :=
  (Slices.joint _ _ (st c) (zeroSlots D c)).precompose (fun x => cutLengthFace D x c)
    (measurable_cut_length_face_for_opening D c)

/-- Mix the true selected child WP slices against the original physical
waist law. Repeated occurrences of its length are substituted as in the
original source. -/
def originalCutChildJointWP (c : Fin D.components) (ν : Measure (PositiveLengths 1)) :
    Measure (PieceTotal W0 D st c) :=
  ν.bind (originalCutChildWPKernel Slices D st c)

private theorem original_cut_child_wp_kernel_apply (c : Fin D.components) (x : PositiveLengths 1)
    (B : Set (PieceTotal W0 D st c)) (hB : MeasurableSet B) :
    originalCutChildWPKernel Slices D st c x B =
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B) x) := by
  let L := cutLengthFace D x c
  let f := (Slices.typeSource _ _ (st c)).toOriginal L.val L.nonnegative
  let j := moduliSlice (pieceReference W0 D st c) L
  have hj : Measurable j := measurable_moduliSlice _ _
  have hf : MeasurePreserving f _ _ :=
    (Slices.typeSource _ _ (st c)).measure_preserving L.val L.nonnegative
  let M := ((Slices.typeSource _ _ (st c)).family.measure L.val L.nonnegative)
  change Measure.map j M B = G.wpMeasure (D.genus c) (D.boundaryCount c) L.val
    ((j ∘ f.symm) ⁻¹' B)
  have he : f ⁻¹' ((j ∘ f.symm) ⁻¹' B) = j ⁻¹' B := by
    ext m
    change j (f.symm (f m)) ∈ B ↔ j m ∈ B
    rw [f.symm_apply_apply]
  rw [Measure.map_apply hj hB,← hf.map_eq,Measure.map_apply hf.measurable
    ((hj.comp f.symm.measurable) hB),he]

theorem original_cut_child_joint_wp_apply (c : Fin D.components) (ν : Measure (PositiveLengths 1))
    (B : Set (PieceTotal W0 D st c)) (hB : MeasurableSet B) :
    originalCutChildJointWP Slices D st c ν B =
      ∫⁻ x : PositiveLengths 1,
        G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
          (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B) x) ∂ν := by
  unfold originalCutChildJointWP
  rw [Measure.bind_apply hB (originalCutChildWPKernel Slices D st c).measurable.aemeasurable]
  exact lintegral_congr (fun x => original_cut_child_wp_kernel_apply Slices D st c x B hB)

private theorem original_cutoff_cover_fibre_sections (c : Fin D.components)
    (ν : Measure (PositiveLengths 1)) (a E : ℝ≥0∞)
    (B : Set (PieceTotal W0 D st c)) (hB : MeasurableSet B)
    (hSub : {y | ¬totalModuliHasOpeningCutoff (pieceReference W0 D st c) (zeroSlots D c) a E y} ⊆ B)
    (hAE : B =ᵐ[originalCutChildJointWP Slices D st c ν]
      {y | ¬totalModuliHasOpeningCutoff (pieceReference W0 D st c) (zeroSlots D c) a E y}) :
    let test := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B)
    (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ test x) ∧
    Measurable (badCutChildTest Slices D st c test) ∧
    (∀ᵐ x ∂ν, test x =ᵐ[G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)]
      physicalBadOpeningFibre Slices D st c x a E) := by
  let μ := originalCutChildJointWP Slices D st c ν
  let bad : Set (PieceTotal W0 D st c) := {y |
    ¬totalModuliHasOpeningCutoff (pieceReference W0 D st c) (zeroSlots D c) a E y}
  let test := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B)
  have hIncl (x : PositiveLengths 1) : physicalBadOpeningFibre Slices D st c x a E ⊆ test x := by
    intro Y hY
    apply hSub
    exact (total_moduli_opening_cutoff_slice (pieceReference W0 D st c) (zeroSlots D c) _ _ _).not.mpr hY
  refine ⟨hIncl,measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hB),?_⟩
  let N := toMeasurable μ (B \ bad)
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNzero : μ N = 0 := (measure_toMeasurable _).trans (ae_eq_set.mp hAE).1
  let K := originalCutChildWPKernel Slices D st c
  have hAve : ∫⁻ x : PositiveLengths 1, K x N ∂ν = 0 := by
    rw [← Measure.bind_apply hN K.measurable.aemeasurable]
    exact hNzero
  have hZero := (lintegral_eq_zero_iff' (K.measurable_coe hN).aemeasurable).mp hAve
  filter_upwards [hZero] with x hx
  let μx := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  have hxN : μx (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' N) x) = 0 :=
    (original_cut_child_wp_kernel_apply Slices D st c x N hN).symm.trans hx
  apply ae_eq_set.mpr
  refine ⟨measure_mono_null ?_ hxN,?_⟩
  · rintro Y ⟨hY,hTrue⟩
    apply subset_toMeasurable μ (B \ bad)
    refine ⟨hY,?_⟩
    intro hFail
    exact hTrue ((total_moduli_opening_cutoff_slice
      (pieceReference W0 D st c) (zeroSlots D c) _ _ _).not.mp hFail)
  · rw [sdiff_eq_empty.mpr (hIncl x),measure_empty]

/-- On the actual joint positive-length cut law the measurable cover
contains all physical failures and agrees with the exact physical
failure event almost everywhere. Its original same-G fibre sections
already define the required jointly measurable cut test. -/
theorem original_joint_wp_opening_bad_cover (c : Fin D.components)
    (ν : Measure (PositiveLengths 1)) (o : ℍ) (a E : ℝ≥0∞)
    (hChoquet : ∀ (ι : Type) [Countable ι] (μ : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U μ) :
    let μ := originalCutChildJointWP Slices D st c ν
    let bad : Set (PieceTotal W0 D st c) := {y |
      ¬totalModuliHasOpeningCutoff (pieceReference W0 D st c) (zeroSlots D c) a E y}
    ∃ B : Set (PieceTotal W0 D st c), MeasurableSet B ∧ bad ⊆ B ∧ B =ᵐ[μ] bad ∧
      let test := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B)
      (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ test x) ∧
      Measurable (badCutChildTest Slices D st c test) ∧
      (∀ᵐ x ∂ν, test x =ᵐ[G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)]
        physicalBadOpeningFibre Slices D st c x a E) := by
  intro μ bad
  obtain ⟨B,hB,hSub,hAE,_⟩ := total_opening_cutoff_borel_rejection
    (pieceReference W0 D st c) (zeroSlots D c) o a E μ hChoquet
  exact ⟨B,hB,hSub,hAE,original_cutoff_cover_fibre_sections Slices D st c ν a E B hB hSub hAE⟩

variable (T : MulticurveTopology.{u,v,w,z} G H) {g k : ℕ}

/-- The measurable original cap screen has an invariant Borel error
test of zero conditional WP measure at almost every physical length. -/
theorem original_cap_joint_wp_opening_bad_cover_with_null_error (hg : 1 ≤ g)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))
    (ν : Measure (PositiveLengths 1)) (p : ℍ) (a E : ℝ≥0∞)
    (hChoquet : ∀ (ι : Type) [Countable ι] (μ : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U μ) :
    let D := T.cut o.val
    let st := T.cut_stable o.val
    let c := originalCapOrbitChild T o
    ∃ F N : ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      Measurable (badCutChildTest Slices D st c F) ∧
      InvariantObservable W0 Slices D st (badCutChildTest Slices D st c F) ∧
      (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ F x) ∧
      (∀ x, F x \ physicalBadOpeningFibre Slices D st c x a E ⊆ N x) ∧
      Measurable (badCutChildTest Slices D st c N) ∧
      InvariantObservable W0 Slices D st (badCutChildTest Slices D st c N) ∧
      (∀ᵐ x ∂ν, G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) (N x) = 0) := by
  intro D st c
  let P := pieceReference W0 D st c
  let Z := zeroSlots D c
  let μ := originalCutChildJointWP Slices D st c ν
  obtain ⟨B,N,hB,hN,hIncl,hGap,hZero,hBInv,hNInv⟩ :=
    total_opening_cutoff_invariant_borel_error P Z p a E μ hChoquet
  let F := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B)
  let J := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' N)
  have hInvariance (U : Set (PieceTotal W0 D st c))
      (hU : ∀ (x : TotalModuli P Z) (s : Fin (D.boundaryCount c) → Bool)
        (b : MulAut (Deck _))
        (hb : PhysicalPeripheralSigns P b s), moduliPeripheralPrecompose P Z b s hb x ∈ U ↔ x ∈ U) :
      InvariantObservable W0 Slices D st
        (badCutChildTest Slices D st c (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' U))) := by
    apply original_cap_cut_joint_fibre_invariant T o Slices hg
    intro x ρ σ q hG hP
    obtain ⟨s,b,hb,hEq⟩ := moduli_slice_equal_after_physical_peripheral_precompose P Z
      (L:=cutLengthFace D x c) ρ σ q hG hP
    change (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli ρ)) ∈ U ↔
      (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli σ)) ∈ U
    rw [←hEq]
    exact hU _ s b hb
  refine ⟨F,J,measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hB),
    hInvariance B hBInv,?_,?_,measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hN),
    hInvariance N hNInv,?_⟩
  · intro x Y hY
    apply hIncl
    exact (total_moduli_opening_cutoff_slice P Z _ _ _).not.mpr hY
  · intro x Y hY
    apply hGap
    refine ⟨hY.1,?_⟩
    intro ht
    exact hY.2 ((total_moduli_opening_cutoff_slice P Z _ _ _).not.mp ht)
  · let K := originalCutChildWPKernel Slices D st c
    have hAve : ∫⁻ x : PositiveLengths 1, K x N ∂ν = 0 := by
      rw [← Measure.bind_apply hN K.measurable.aemeasurable]
      exact hZero
    filter_upwards [(lintegral_eq_zero_iff' (K.measurable_coe hN).aemeasurable).mp hAve] with x hx
    exact (original_cut_child_wp_kernel_apply Slices D st c x N hN).symm.trans hx

/-- The exact rejection cover on a selected original cap is jointly
measurable and invariant under the original physical cut relation. Its
fixed-waist WP sections retain the true physical failure probability. -/
theorem original_cap_joint_wp_opening_bad_cover (hg : 1 ≤ g)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))
    (ν : Measure (PositiveLengths 1)) (p : ℍ) (a E : ℝ≥0∞)
    (hChoquet : ∀ (ι : Type) [Countable ι] (μ : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U μ) :
    let D := T.cut o.val
    let st := T.cut_stable o.val
    let c := originalCapOrbitChild T o
    ∃ F : ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      Measurable (badCutChildTest Slices D st c F) ∧
      InvariantObservable W0 Slices D st (badCutChildTest Slices D st c F) ∧
      (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ F x) ∧
      (∀ᵐ x ∂ν, F x =ᵐ[G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)]
        physicalBadOpeningFibre Slices D st c x a E) := by
  intro D st c
  obtain ⟨F,N,hF,hInv,hSub,hGap,_,_,hNull⟩ :=
    original_cap_joint_wp_opening_bad_cover_with_null_error Slices T hg o ν p a E hChoquet
  refine ⟨F,hF,hInv,hSub,?_⟩
  filter_upwards [hNull] with x hx
  apply ae_eq_set.mpr
  refine ⟨measure_mono_null (hGap x) hx,?_⟩
  rw [sdiff_eq_empty.mpr (hSub x),measure_empty]

end WP.V5.DenseCapCount
