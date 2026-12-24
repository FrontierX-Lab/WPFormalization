import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.Local.AxisIntersection.Axial
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! Borel tests for the actual axial and parabolic peripheral holonomies
with their original labels and physical boundary lengths. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier

private abbrev project : SL(2, ℝ) → PSL2 := QuotientGroup.mk

private theorem projective_lifts_scalar {A B : SL(2, ℝ)} (h : project A = project B) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ B.val = s • A.val := by
  have hc : A⁻¹ * B ∈ Subgroup.center SL(2, ℝ) := QuotientGroup.eq.mp h
  obtain ⟨s, hs, hScalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  refine ⟨s, by simpa using hs, ?_⟩
  have he : B = A * (A⁻¹ * B) := by group
  calc
    B.val = A.val * (A⁻¹ * B).val := congrArg Subtype.val he
    _ = A.val * Matrix.scalar (Fin 2) s := by rw [hScalar]
    _ = _ := by
      change A.val * Matrix.diagonal (fun _ : Fin 2 => s) = s • A.val
      exact (Matrix.smul_eq_mul_diagonal A.val s).symm

private theorem abs_trace_projective_eq {A B : SL(2, ℝ)} (h : project A = project B) :
    |Matrix.trace A.val| = |Matrix.trace B.val| := by
  obtain ⟨s, hs, hB⟩ := projective_lifts_scalar h
  have hsAbs : |s| = 1 := by
    have h := congrArg Real.sqrt hs
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using h
  rw [hB, Matrix.trace_smul, smul_eq_mul, abs_mul, hsAbs, one_mul]

private theorem scalar_of_central (A : SL(2, ℝ)) :
    project A = 1 ↔ A.val ∈ range (Matrix.scalar (Fin 2)) := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ :=
      Matrix.SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff A).mp h)
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hd := congrArg Matrix.det hs
    rw [A.property] at hd
    have hs₂ : s ^ 2 = 1 := by simpa [Matrix.det_fin_two, Matrix.scalar] using hd
    exact (QuotientGroup.eq_one_iff A).mpr
      (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨s, by simpa using hs₂, hs⟩)

private theorem abs_trace_eq_two_of_discr_zero (A : SL(2, ℝ)) :
    A.val.discr = 0 ↔ |Matrix.trace A.val| = 2 := by
  rw [Matrix.discr_fin_two, A.property]
  constructor
  · intro h
    have hs : (Matrix.trace A.val) ^ 2 = (2 : ℝ) ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ht | ht <;> norm_num [ht]
  · intro h
    have hs := congrArg (fun x : ℝ => x ^ 2) h
    rw [sq_abs] at hs
    nlinarith

/-- The absolute trace is continuous on the original real projective group. -/
def originalAbsoluteTrace (g : PSL2) : ℝ :=
  |Matrix.trace (QuotientGroup.mk_surjective g).choose.val|

@[simp] theorem originalAbsoluteTrace_project (A : SL(2, ℝ)) :
    originalAbsoluteTrace (project A) = |Matrix.trace A.val| :=
  abs_trace_projective_eq (QuotientGroup.mk_surjective (project A)).choose_spec

theorem continuous_originalAbsoluteTrace : Continuous originalAbsoluteTrace := by
  apply (QuotientGroup.isOpenQuotientMap_mk
    (N := Subgroup.center SL(2, ℝ))).continuous_comp_iff.mp
  rw [show originalAbsoluteTrace ∘ project = fun A : SL(2, ℝ) => |Matrix.trace A.val| by
    funext A
    exact originalAbsoluteTrace_project A]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace.abs

/-- Nonidentity projective elements with absolute trace two are precisely
the original parabolics. -/
theorem isParabolicPSL_iff_originalAbsoluteTrace (g : PSL2) :
    IsParabolicPSL g ↔ g ≠ 1 ∧ originalAbsoluteTrace g = 2 := by
  constructor
  · rintro ⟨A, rfl, hScalar, hDiscr⟩
    rw [originalAbsoluteTrace_project]
    exact ⟨fun h => hScalar ((scalar_of_central A).mp h),
      (abs_trace_eq_two_of_discr_zero A).mp hDiscr⟩
  · rintro ⟨hNe, hTrace⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    rw [originalAbsoluteTrace_project] at hTrace
    exact ⟨A, rfl, fun h => hNe ((scalar_of_central A).mpr h),
      (abs_trace_eq_two_of_discr_zero A).mpr hTrace⟩

theorem measurableSet_isParabolicPSL : MeasurableSet {g : PSL2 | IsParabolicPSL g} := by
  simp_rw [isParabolicPSL_iff_originalAbsoluteTrace]
  exact (measurableSet_singleton (1 : PSL2)).compl.inter
    (isClosed_eq continuous_originalAbsoluteTrace continuous_const).measurableSet

/-- The original metric infimum defining physical length is Borel, including
all zero-length loci. -/
theorem measurable_original_physicalLength : Measurable physicalLength := by
  apply measurable_of_Iio
  intro x
  have h : physicalLength ⁻¹' Iio x = ⋃ z : ℍ, {g : PSL2 | dist z (g • z) < x} := by
    ext g
    change physicalLength g < x ↔ _
    have hBelow : BddBelow (range (fun z : ℍ => dist z (g • z))) :=
      ⟨0, fun y ⟨z, hz⟩ => hz ▸ dist_nonneg⟩
    rw [physicalLength, csInf_lt_iff hBelow ⟨_, mem_range_self UpperHalfPlane.I⟩]
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨_, mem_range_self z, hz⟩
  rw [h]
  exact (isOpen_iUnion fun z =>
    isOpen_lt (continuous_const.dist (continuous_id.smul continuous_const))
      continuous_const).measurableSet

private abbrev PositiveTraceSL := {A : SL(2, ℝ) | 2 < Matrix.trace A.val}

private def positiveProject : PositiveTraceSL → PSL2 := fun A => project A.val

private theorem positiveProject_openEmbedding : IsOpenEmbedding positiveProject := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  · intro A B h
    obtain ⟨s, hs, hCov⟩ := projective_lifts_scalar h
    have hs' : s ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with rfl | hn
    · exact Subtype.ext (Subtype.ext (by simpa using hCov.symm))
    · have hTr := congrArg Matrix.trace hCov
      have hA := A.property
      have hB := B.property
      change 2 < Matrix.trace A.val.val at hA
      change 2 < Matrix.trace B.val.val at hB
      rw [hn, Matrix.trace_smul, smul_eq_mul] at hTr
      norm_num at hTr
      linarith only [hA,hB,hTr]
  · have hOpen : IsOpen (PositiveTraceSL : Set SL(2, ℝ)) :=
      isOpen_lt continuous_const Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace
    exact QuotientGroup.isOpenMap_coe.comp hOpen.isOpenMap_subtype_val

private theorem positiveProject_range :
    range positiveProject = {g : PSL2 | IsAxial g} := by
  ext g
  constructor
  · rintro ⟨A, rfl⟩
    exact (isAxial_mk_iff A.val).mpr
      (A.property.trans_le (le_abs_self _))
  · intro h
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    have ht := (isAxial_mk_iff A).mp h
    by_cases hp : 0 ≤ Matrix.trace A.val
    · rw [abs_of_nonneg hp] at ht
      exact ⟨⟨A, ht⟩, rfl⟩
    · have ht' : 2 < Matrix.trace (-A).val := by
        change 2 < Matrix.trace (-A.val)
        rwa [Matrix.trace_neg, ← abs_of_nonpos (le_of_not_ge hp)]
      exact ⟨⟨-A, ht'⟩,
        WP.V5.Local.BorderedWP.TraceCoordinates.projective_class_neg_eq A⟩

/-- Axial projective elements have an actual continuous local SL lift, chosen
by its positive trace. -/
theorem exists_continuousAt_axial_SL_lift (g : PSL2) (hg : IsAxial g) :
    ∃ A : PSL2 → SL(2, ℝ), ContinuousAt A g ∧ project (A g) = g ∧
      ∀ᶠ h in 𝓝 g, project (A h) = h := by
  classical
  let U := range positiveProject
  let e := positiveProject_openEmbedding.isEmbedding.toHomeomorph
  have hU : IsOpen U := positiveProject_openEmbedding.isOpen_range
  have hm : g ∈ U := by simpa only [U, positiveProject_range, mem_ofPred_eq] using hg
  let A (h : PSL2) : SL(2, ℝ) := if hh : h ∈ U then (e.symm ⟨h, hh⟩).val else 1
  have hcoe (h : PSL2) (hh : h ∈ U) : project (A h) = h := by
    rw [show A h = (e.symm ⟨h, hh⟩).val from dite_eq_left hh]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)
  have hcont : ContinuousOn A U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hC : Continuous (fun h : U => (e.symm h).val) :=
      continuous_subtype_val.comp e.symm.continuous
    apply hC.congr
    intro h
    change (e.symm h).val = A h
    rw [show A h = (e.symm h).val from dite_eq_left h.property]
  have hNear : ∀ᶠ h in 𝓝 g, h ∈ U := hU.mem_nhds hm
  exact ⟨A, hcont.continuousAt (hU.mem_nhds hm), hcoe g hm,
    hNear.mono fun h hh => hcoe h hh⟩

/-- The hyperbolic elements have their unique positive-trace lift on
the actual projective group, continuously throughout the axial locus. -/
def positiveAxialSLLift (g : {h : PSL2 // IsAxial h}) : SL(2, ℝ) :=
  (positiveProject_openEmbedding.isEmbedding.toHomeomorph.symm
    ⟨g.val,positiveProject_range.symm ▸ g.property⟩).val

theorem continuous_positiveAxialSLLift : Continuous positiveAxialSLLift := by
  exact continuous_subtype_val.comp
    (positiveProject_openEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem positiveAxialSLLift_trace (g : {h : PSL2 // IsAxial h}) :
    2 < Matrix.trace (positiveAxialSLLift g).val :=
  (positiveProject_openEmbedding.isEmbedding.toHomeomorph.symm
    ⟨g.val,positiveProject_range.symm ▸ g.property⟩).property

@[simp] theorem positiveAxialSLLift_project (g : {h : PSL2 // IsAxial h}) :
    project (positiveAxialSLLift g) = g.val :=
  congrArg Subtype.val (positiveProject_openEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨g.val,positiveProject_range.symm ▸ g.property⟩)

#print axioms continuous_positiveAxialSLLift
#print axioms positiveAxialSLLift_trace
#print axioms positiveAxialSLLift_project
#print axioms continuous_originalAbsoluteTrace
#print axioms measurableSet_isParabolicPSL
#print axioms measurable_original_physicalLength

end WP.V5.Local.BorderedSource
