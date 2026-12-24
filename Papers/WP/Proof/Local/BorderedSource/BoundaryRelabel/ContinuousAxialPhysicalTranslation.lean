import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The exact signed unit-speed axial translation depends continuously
on the actual marked holonomy and real physical twist parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar
open WP.V5.RootedHolonomy.PositiveFrame (project)

abbrev AxialPSL := {g : PSL2 // IsAxial g}

private theorem axialLift_traceAbs (g : AxialPSL) :
    2 < |Matrix.trace (positiveAxialSLLift g).val| :=
  (positiveAxialSLLift_trace g).trans_le (le_abs_self _)

private def axialLength (g : AxialPSL) : ℝ := traceLength (positiveAxialSLLift g)

private theorem axialLength_pos (g : AxialPSL) : 0 < axialLength g :=
  traceLength_pos _ (axialLift_traceAbs g)

private theorem axialLength_spec (g : AxialPSL) : physicalLength g.val = axialLength g := by
  rw [←positiveAxialSLLift_project g]
  exact translationLength_eq_traceLength _ (axialLift_traceAbs g)

private theorem continuous_axialLength : Continuous axialLength := by
  have h := continuous_positiveAxialSLLift
  have hTr := Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace.comp h
  exact continuous_const.mul
    (Real.continuousOn_arcosh.comp_continuous (hTr.abs.div_const 2)
      (fun g => show 1 ≤ |Matrix.trace (positiveAxialSLLift g).val| / 2 from
        by linarith [axialLift_traceAbs g]))

private def axialFrame (g : AxialPSL) : SL(2, ℝ) :=
  (normal_form_of_trace_pos (positiveAxialSLLift g) (positiveAxialSLLift_trace g)).choose

private theorem axialFrame_spec (g : AxialPSL) :
    positiveAxialSLLift g = axialFrame g * diagonal (axialLength g) * (axialFrame g)⁻¹ :=
  (normal_form_of_trace_pos (positiveAxialSLLift g) (positiveAxialSLLift_trace g)).choose_spec

/-- The physical translation in the actual cuff frame is canonical,
including the orientation determined by the actual primitive. -/
def actualAxialPhysicalTranslation (g : AxialPSL) (t : ℝ) : PSL2 :=
  physicalAxisTranslation (axialFrame g) t

theorem actualAxialPhysicalTranslation_period (g : AxialPSL) :
    actualAxialPhysicalTranslation g (physicalLength g.val) = g.val := by
  rw [axialLength_spec]
  exact (congrArg project (axialFrame_spec g).symm).trans (positiveAxialSLLift_project g)

theorem actualAxialPhysicalTranslation_eq_of_frame (g : AxialPSL) (P : SL(2, ℝ))
    (hP : g.val = physicalAxisTranslation P (physicalLength g.val)) (t : ℝ) :
    actualAxialPhysicalTranslation g t = physicalAxisTranslation P t :=
  actual_twist_translation_eq_of_normalizations _ _ _ (by rw [axialLength_spec]; exact axialLength_pos g)
    ((actualAxialPhysicalTranslation_period g).trans hP) t

theorem exists_actualAxialPhysicalTranslation_frame (g : AxialPSL) :
    ∃ P : SL(2,ℝ), 0 < physicalLength g.val ∧
      g.val = physicalAxisTranslation P (physicalLength g.val) ∧
      ∀ t, actualAxialPhysicalTranslation g t = physicalAxisTranslation P t := by
  refine ⟨axialFrame g,?_, (actualAxialPhysicalTranslation_period g).symm, fun _ => rfl⟩
  rw [axialLength_spec]
  exact axialLength_pos g

theorem actualAxialPhysicalTranslation_add (g : AxialPSL) (t u : ℝ) :
    actualAxialPhysicalTranslation g (t+u) =
      actualAxialPhysicalTranslation g t * actualAxialPhysicalTranslation g u := by
  change project (axialFrame g * diagonal (t+u) * (axialFrame g)⁻¹) =
    project (axialFrame g * diagonal t * (axialFrame g)⁻¹) *
    project (axialFrame g * diagonal u * (axialFrame g)⁻¹)
  rw [←map_mul,diagonal_add]
  congr 1
  group

theorem actualAxialPhysicalTranslation_zero (g : AxialPSL) :
    actualAxialPhysicalTranslation g 0 = 1 := by
  have h := actualAxialPhysicalTranslation_add g 0 0
  rw [zero_add] at h
  have he : actualAxialPhysicalTranslation g 0 * actualAxialPhysicalTranslation g 0 =
      actualAxialPhysicalTranslation g 0 * 1 := h.symm.trans (mul_one _).symm
  exact mul_left_cancel he

theorem actualAxialPhysicalTranslation_commute (g : AxialPSL) (t : ℝ) :
    Commute (actualAxialPhysicalTranslation g t) g.val := by
  rw [←actualAxialPhysicalTranslation_period g]
  show actualAxialPhysicalTranslation g t * actualAxialPhysicalTranslation g (physicalLength g.val) =
    actualAxialPhysicalTranslation g (physicalLength g.val) * actualAxialPhysicalTranslation g t
  rw [←actualAxialPhysicalTranslation_add,←actualAxialPhysicalTranslation_add,add_comm]

private def spectralGap (t : ℝ) : ℝ := Real.exp (t/2) - Real.exp (-(t/2))

private theorem continuous_spectralGap : Continuous spectralGap := by
  exact (Real.continuous_exp.comp (continuous_id.div_const 2)).sub
    (Real.continuous_exp.comp (continuous_id.div_const 2).neg)

private theorem spectralGap_ne (t : ℝ) (ht : 0 < t) : spectralGap t ≠ 0 := by
  exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -(t/2) < t/2)).ne'

private def axialScale (L t : ℝ) : ℝ := spectralGap t / spectralGap L

private def axialShift (L t : ℝ) : ℝ := Real.exp (-(t/2)) - axialScale L t * Real.exp (-(L/2))

private theorem diagonal_interpolation (L t : ℝ) (hL : 0 < L) :
    (diagonal t).val = axialScale L t • (diagonal L).val +
      axialShift L t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [diagonal_val,diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply,Matrix.add_apply,axialShift]
  · have he : axialScale L t * spectralGap L = spectralGap t :=
      div_mul_cancel₀ _ (spectralGap_ne _ hL)
    calc
      _ = spectralGap t + Real.exp (-(t/2)) := by unfold spectralGap; ring
      _ = _ := by rw [←he]; unfold spectralGap; ring
  · simp only [←Real.exp_neg]
    ring

private def axialMatrix (g : AxialPSL) (t : ℝ) : SL(2, ℝ) :=
  axialFrame g * diagonal t * (axialFrame g)⁻¹

private theorem axialMatrix_interpolation (g : AxialPSL) (t : ℝ) :
    (axialMatrix g t).val = axialScale (axialLength g) t • (positiveAxialSLLift g).val +
      axialShift (axialLength g) t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let P := axialFrame g
  have hA : P.val * (diagonal (axialLength g)).val * (P⁻¹).val = (positiveAxialSLLift g).val :=
    congrArg (fun B : SL(2,ℝ) => B.val) (axialFrame_spec g).symm
  have hInv : P.val * (P⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg (fun B : SL(2,ℝ) => B.val) (mul_inv_cancel P)
  change P.val * (diagonal t).val * (P⁻¹).val = _
  rw [diagonal_interpolation _ _ (axialLength_pos g),Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,mul_one,hA,hInv]

/-- The literal physical translation is jointly continuous on the
original axial locus and real time. No frame has to be chosen continuously. -/
theorem continuous_actualAxialPhysicalTranslation :
    Continuous fun p : AxialPSL × ℝ => actualAxialPhysicalTranslation p.1 p.2 := by
  have hLength : Continuous fun p : AxialPSL × ℝ => axialLength p.1 :=
    continuous_axialLength.comp continuous_fst
  have hTime : Continuous fun p : AxialPSL × ℝ => p.2 := continuous_snd
  have hScale : Continuous fun p : AxialPSL × ℝ => axialScale (axialLength p.1) p.2 :=
    (continuous_spectralGap.comp hTime).div (continuous_spectralGap.comp hLength)
      (fun p => spectralGap_ne _ (axialLength_pos p.1))
  have hShift : Continuous fun p : AxialPSL × ℝ => axialShift (axialLength p.1) p.2 :=
    (Real.continuous_exp.comp (hTime.div_const 2).neg).sub
      (hScale.mul (Real.continuous_exp.comp (hLength.div_const 2).neg))
  have hMat :
      Continuous fun p : AxialPSL × ℝ =>
        axialScale (axialLength p.1) p.2 • (positiveAxialSLLift p.1).val +
          axialShift (axialLength p.1) p.2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (hScale.smul (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
      (continuous_positiveAxialSLLift.comp continuous_fst))).add (hShift.smul continuous_const)
  have hMatrix : Continuous fun p : AxialPSL × ℝ => axialMatrix p.1 p.2 := by
    apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
    exact hMat.congr (fun p => (axialMatrix_interpolation p.1 p.2).symm)
  exact QuotientGroup.continuous_mk.comp hMatrix

#print axioms actualAxialPhysicalTranslation_period
#print axioms actualAxialPhysicalTranslation_eq_of_frame
#print axioms exists_actualAxialPhysicalTranslation_frame
#print axioms actualAxialPhysicalTranslation_add
#print axioms actualAxialPhysicalTranslation_zero
#print axioms actualAxialPhysicalTranslation_commute
#print axioms continuous_actualAxialPhysicalTranslation

end WP.V5.BoundaryRelabelProposal
