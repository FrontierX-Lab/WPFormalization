import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.NullBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.JointLaw

/-! Right-angle equalities at any actual cubic vertex are null for the
original fixed-size marked code. Both directions of the cut inverse may
therefore use the strict half-type cells on this full-measure subset. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Set Common VertexRoot CyclicReroot FiniteUniformRootMark
open Common.Followup
open WP.V5.Brownian.BC.Geometry

private def cubicCoordinateIndex : (s : Shape) → CubicIndex s → Fin s.numNodes
  | .nil, c => Empty.elim c
  | .node () l r, .inl _ => ⟨0,by simp only [BinaryTree.numNodes]; omega⟩
  | .node () l r, .inr (.inl c) => ⟨(cubicCoordinateIndex l c).val + 1,by
      have := (cubicCoordinateIndex l c).isLt
      simp only [BinaryTree.numNodes]
      omega⟩
  | .node () l r, .inr (.inr c) => ⟨l.numNodes + (cubicCoordinateIndex r c).val + 1,by
      have := (cubicCoordinateIndex r c).isLt
      simp only [BinaryTree.numNodes]
      omega⟩

private theorem cubicAngles_eq_coordinate (s : Shape) (x : Coordinates s) (c : CubicIndex s) :
    cubicAngles s x c = x (cubicCoordinateIndex s c) := by
  induction s with
  | nil => exact Empty.elim c
  | node u l r hl hr =>
    cases u
    rcases c with _ | (c | c)
    · rfl
    · change cubicAngles l (leftCoordinates l r x) c = _
      rw [hl]
      rfl
    · change cubicAngles r (rightCoordinates l r x) c = _
      rw [hr]
      rfl

def noRightCubicAngles (t : FiniteTree) : Prop :=
  ∀ c : CubicIndex t.1,
    let ab := cubicAngles t.1 t.2 c
    ab.1 ≠ Real.pi/2 ∧ ab.2 ≠ Real.pi/2 ∧ ab.1+ab.2 ≠ Real.pi/2

theorem measurableSet_noRightCubicAngles : MeasurableSet {t : FiniteTree | noRightCubicAngles t} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  change Measurable (fun x : Coordinates s => ∀ c : CubicIndex s,
    let ab := cubicAngles s x c
    ab.1 ≠ Real.pi / 2 ∧ ab.2 ≠ Real.pi / 2 ∧ ab.1 + ab.2 ≠ Real.pi / 2)
  apply Measurable.forall
  intro c
  have h : Measurable (fun x : Coordinates s => x (cubicCoordinateIndex s c)) :=
    measurable_pi_apply _
  let G (x : Coordinates s) := x (cubicCoordinateIndex s c)
  have h1 : MeasurableSet {x : Coordinates s | (G x).1 ≠ Real.pi / 2} :=
    (measurableSet_eq_fun (measurable_fst.comp h) measurable_const).compl
  have h2 : MeasurableSet {x : Coordinates s | (G x).2 ≠ Real.pi / 2} :=
    (measurableSet_eq_fun (measurable_snd.comp h) measurable_const).compl
  have h3 : MeasurableSet {x : Coordinates s | (G x).1 + (G x).2 ≠ Real.pi / 2} :=
    (measurableSet_eq_fun ((measurable_fst.comp h).add (measurable_snd.comp h))
      measurable_const).compl
  simp only [cubicAngles_eq_coordinate]
  exact (h1.inter (h2.inter h3)).mem

theorem angleVolume_ae_noRightCubicAngles (s : Shape) :
    ∀ᵐ x ∂WP.V5.BC.angleVolume s, noRightCubicAngles ⟨s,x⟩ := by
  have hr : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi/2 := by simp [ae_iff]
  have h1 : ∀ᵐ ab : ℝ × ℝ ∂volume, ab.1 ≠ Real.pi/2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hr
  have h2 : ∀ᵐ ab : ℝ × ℝ ∂volume, ab.2 ≠ Real.pi/2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hr
  have h3 : ∀ᵐ ab : ℝ × ℝ ∂volume, ab.1+ab.2 ≠ Real.pi/2 := by
    simpa only [ae_iff,not_not] using volume_sum_eq_zero (Real.pi/2)
  have h := h1.and (h2.and h3)
  change ∀ᵐ x : Coordinates s ∂WP.V5.BC.angleVolume s, ∀ c : CubicIndex s,
    let ab := cubicAngles s x c
    ab.1 ≠ Real.pi / 2 ∧ ab.2 ≠ Real.pi / 2 ∧ ab.1 + ab.2 ≠ Real.pi / 2
  apply ae_all_iff.mpr
  intro c
  have hp := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin s.numNodes => (volume : Measure (ℝ × ℝ))) (cubicCoordinateIndex s c)).ae h
  filter_upwards [hp] with x hx
  simpa only [cubicAngles_eq_coordinate] using hx

theorem fixedSizeTreeMeasure_ae_noRightCubicAngles (N : ℕ) :
    ∀ᵐ t ∂fixedSizeTreeMeasure 0 N, noRightCubicAngles t := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro s
  split_ifs with hs
  · apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable
      measurableSet_noRightCubicAngles).mpr
    rw [Common.Followup.cellMeasure_eq_strict]
    exact ae_restrict_of_ae (angleVolume_ae_noRightCubicAngles s)
  · simp

theorem markedCodeLaw_ae_noRightCubicAngles (N : ℕ) :
    ∀ᵐ q ∂markedCodeLaw 0 N, noRightCubicAngles (forgetMark q) := by
  apply (ae_map_iff measurable_forgetMark.aemeasurable measurableSet_noRightCubicAngles).mp
  rw [markedCodeLaw_forget]
  exact fixedSizeTreeMeasure_ae_noRightCubicAngles N

end WP.V5.Brownian.BC.FiniteForestCoding
