import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOneCrossingLengthRegularity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStableLetterLengthProfile
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSignedTorusReciprocity

/-! A genuine once-crossing original cuff change preserves the full
marked WP measure, with its actual physical twists on every common cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_inv)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D E : ReferencePants R P g} {L : Fin n → ℝ}

private theorem torus_measurable_FN_chart_rep (C : MeasurablePhysicalFNCoordinates D L)
    (p : PositiveFNDomain g n) :
    ∃ ρ : BorderedWP.MarkedRepresentation P L, C.chart (BorderedWP.toMarkedClass ρ) = p := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (C.chart.symm p)
  exact ⟨ρ, (congrArg C.chart hρ).trans (C.chart.apply_symm_apply p)⟩

private theorem torus_measurable_FN_chart_curve
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (i : Fin (pantsDimension g n)) (S : NonseparatingSides (D.sides i))
    (ρ : BorderedWP.MarkedRepresentation P L) :
    ∃ τ : ℝ → BorderedWP.MarkedRepresentation P L,
      (∀ t, BorderedWP.PhysicalTwistRelation D i ρ (τ t) t) ∧
      (∀ t, ∃ F : SL(2, ℝ), NonseparatingTwistRelation S ρ.val (τ t).val F t) ∧
      ∀ t, ((C₀.chart.symm.trans C₁.chart) (borderedFNTwistCoordinate i
          (C₀.chart (BorderedWP.toMarkedClass ρ)) t)).val.1 i =
        physicalLength ((τ t).val.hom (E.axis i).deck) := by
  choose τ hτ using C₀.physicalTwists ρ i
  refine ⟨τ, hτ, fun t => ?_, fun t => ?_⟩
  · obtain ⟨F, hSep | ⟨T, _, hT⟩⟩ := hτ t
    · exact (hSep.1.1 S.stableLetter S.sideImage).elim
    · exact ⟨F, nonseparatingTwistRelation_change_stableLetter T S ρ.val (τ t).val F t hT⟩
  · rw [← C₀.actualTwist _ _ _ _ (hτ t)]
    change (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass (τ t))))).val.1 i = _
    rw [C₀.chart.symm_apply_apply, C₁.actualLength]

/-- The full original marked FN measures agree across an actual elementary
torus replacement with either orientation of its original periods. -/
theorem original_measurable_ambient_signed_once_crossing_cuff_measure
    (i : Fin (pantsDimension g n))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (S : NonseparatingSides (D.sides i)) (T : NonseparatingSides (E.sides i))
    (hS : S.stableLetter = (E.axis i).deck ∨ S.stableLetter = (E.axis i).deck⁻¹)
    (hT : T.stableLetter = (D.axis i).deck ∨ T.stableLetter = (D.axis i).deck⁻¹) :
    C₀.measure = C₁.measure := by
  let H := C₀.chart.symm.trans C₁.chart
  have hH : MeasurePreserving H (positiveCoordinateMeasure g n)
      (positiveCoordinateMeasure g n) := by
    apply coordinate_changed_cuff_measure_of_physical_reciprocity i H
    · intro p j
      obtain ⟨ρ, rfl⟩ := torus_measurable_FN_chart_rep C₀ p
      change (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass ρ)))).val.1 j.val = _
      rw [C₀.chart.symm_apply_apply, C₁.actualLength]
      have h := original_same_trace_measurable_chart_reads_physical_cuff l C₀ j.val j.val (hTrace j)
      exact (h.1 ρ).symm
    · intro p j t
      obtain ⟨ρ, rfl⟩ := torus_measurable_FN_chart_rep C₀ p
      obtain ⟨τ, hτ⟩ := C₀.physicalTwists ρ j.val t
      rw [← C₀.actualTwist ρ τ j.val t hτ]
      change C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass τ))) =
        borderedFNTwistCoordinate j.val
          (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass ρ)))) t
      rw [C₀.chart.symm_apply_apply, C₀.chart.symm_apply_apply]
      have h := original_same_trace_measurable_chart_reads_physical_cuff l C₁
        j.val j.val (hTrace j).symm
      exact h.2 ρ τ t hτ
    · intro p
      obtain ⟨ρ, hρ⟩ := torus_measurable_FN_chart_rep C₀ p
      obtain ⟨τ, hτ, _, hRead⟩ := torus_measurable_FN_chart_curve C₀ C₁ i S ρ
      obtain ⟨a, b, hBound, hProfile⟩ :=
        original_stable_letter_length_exponential_profile D i S ρ τ hτ
      have hWord (t : ℝ) : physicalLength ((τ t).val.hom (E.axis i).deck) =
          physicalLength ((τ t).val.hom S.stableLetter) := by
        rcases hS with h | h
        · rw [h]
        · rw [h, map_inv, physicalLength_inv]
      have he (t : ℝ) := (hRead t).trans ((hWord t).trans (hProfile t))
      rw [hρ] at he
      exact one_crossing_physical_length_fibre_regular _ a b hBound he
    · intro p
      obtain ⟨ρ, hρ⟩ := torus_measurable_FN_chart_rep C₁ p
      obtain ⟨τ, hτ, _, hRead⟩ := torus_measurable_FN_chart_curve C₁ C₀ i T ρ
      obtain ⟨a, b, hBound, hProfile⟩ :=
        original_stable_letter_length_exponential_profile E i T ρ τ hτ
      have hWord (t : ℝ) : physicalLength ((τ t).val.hom (D.axis i).deck) =
          physicalLength ((τ t).val.hom T.stableLetter) := by
        rcases hT with h | h
        · rw [h]
        · rw [h, map_inv, physicalLength_inv]
      have he (t : ℝ) := (hRead t).trans ((hWord t).trans (hProfile t))
      rw [hρ] at he
      exact one_crossing_physical_length_fibre_regular _ a b hBound he
    · intro p
      obtain ⟨ρ, hρ⟩ := torus_measurable_FN_chart_rep C₀ p
      obtain ⟨τ, _, hTau, hRead₀⟩ := torus_measurable_FN_chart_curve C₀ C₁ i S ρ
      obtain ⟨σ, _, hSigma, hRead₁⟩ := torus_measurable_FN_chart_curve C₁ C₀ i T ρ
      obtain ⟨A, hA⟩ := hTau 0
      obtain ⟨B, hB⟩ := hSigma 0
      obtain ⟨a, b, hd₀, hd₁, hAbs⟩ := actual_signed_torus_twist_length_absolute_reciprocity S T ρ.val
        (fun t => (τ t).val) (fun t => (σ t).val) A B hA.1 hB.1 hTau hSigma hS hT
      have hr : H p = C₁.chart (BorderedWP.toMarkedClass ρ) := by
        rw [← hρ]
        exact congrArg C₁.chart (C₀.chart.symm_apply_apply _)
      rw [hρ] at hRead₀
      rw [← hr] at hRead₁
      exact ⟨a, b, (funext hRead₀).symm ▸ hd₀, (funext hRead₁).symm ▸ hd₁, hAbs⟩
  have hComp : (C₁.chart.symm : PositiveFNDomain g n → BorderedWP.MarkedClass P L) ∘ H =
      C₀.chart.symm := by
    funext p
    exact C₁.chart.symm_apply_apply _
  rw [MeasurablePhysicalFNCoordinates.measure, MeasurablePhysicalFNCoordinates.measure, ← hComp,
    ← Measure.map_map C₁.chart.symm.measurable H.measurable, hH.map_eq]

/-- A genuine elementary torus replacement with opposite signed original
crossings preserves the two full original marked FN measures. -/
theorem original_measurable_ambient_once_crossing_cuff_measure
    (i : Fin (pantsDimension g n))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (S : NonseparatingSides (D.sides i)) (T : NonseparatingSides (E.sides i))
    (hS : S.stableLetter = (E.axis i).deck) (hT : T.stableLetter = (D.axis i).deck⁻¹) :
    C₀.measure = C₁.measure :=
  original_measurable_ambient_signed_once_crossing_cuff_measure i l C₀ C₁ hTrace S T
    (Or.inl hS) (Or.inr hT)

end WP.V5.BoundaryRelabelProposal
