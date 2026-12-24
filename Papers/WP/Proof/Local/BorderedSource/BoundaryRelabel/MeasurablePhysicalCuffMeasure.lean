import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCrossedLengthFibres

/-! The same original marked measure is recovered along an intermediate
genuine change of cuff recorded by measurable physical FN coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

/-- The intermediate coordinate chart need only be measurable for the
WP calculation. Lengths and twists still use the literal original relations. -/
structure MeasurablePhysicalFNCoordinates {R : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) (L : Fin n → ℝ) where
  chart : BorderedWP.MarkedClass P L ≃ᵐ PositiveFNDomain g n
  physicalTwists : ∀ (rho : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n)) (t : ℝ),
    ∃ tau : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation D i rho tau t
  actualLength : ∀ (rho : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n)),
    (chart (BorderedWP.toMarkedClass rho)).val.1 i = physicalLength (rho.val.hom (D.axis i).deck)
  actualTwist : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n)) (t : ℝ),
    BorderedWP.PhysicalTwistRelation D i rho tau t →
      chart (BorderedWP.toMarkedClass tau) = borderedFNTwistCoordinate i (chart (BorderedWP.toMarkedClass rho)) t

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D E : ReferencePants R P g} {L : Fin n → ℝ}

/-- Keep the original chart and literal twisted representatives. -/
def MeasurablePhysicalFNCoordinates.ofClassical (C : BorderedWP.ClassicalFNCoordinates D L) :
    MeasurablePhysicalFNCoordinates D L where
  chart := C.chart.toMeasurableEquiv
  physicalTwists rho i t := (C.physicalTwists rho i t).exists
  actualLength := C.actualLength
  actualTwist rho tau i t h := Subtype.ext (C.actualTwist rho tau i t h)

/-- The coordinate measure on an intermediate marked chart. -/
def MeasurablePhysicalFNCoordinates.measure (C : MeasurablePhysicalFNCoordinates D L) :
    Measure (BorderedWP.MarkedClass P L) :=
  (positiveCoordinateMeasure g n).map C.chart.symm

theorem MeasurablePhysicalFNCoordinates.measure_ofClassical (C : BorderedWP.ClassicalFNCoordinates D L) :
    (ofClassical C).measure = BorderedWP.markedFNMeasure C := rfl

private theorem measurable_physical_chart_representative (C : MeasurablePhysicalFNCoordinates D L)
    (p : PositiveFNDomain g n) :
    ∃ rho : BorderedWP.MarkedRepresentation P L, C.chart (BorderedWP.toMarkedClass rho) = p := by
  obtain ⟨rho,h⟩ := Quot.exists_rep (C.chart.symm p)
  exact ⟨rho,(congrArg C.chart h).trans (C.chart.apply_symm_apply p)⟩

private theorem measurable_physical_twist_length_readout
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (rho : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n)) :
    ∃ f : ℝ → BorderedWP.MarkedRepresentation P L,
      (∀ t, ∃ A, SeparatingTwistRelation (D.sides i) rho.val (f t).val A t) ∧
      ∀ t, ((C₀.chart.symm.trans C₁.chart) (borderedFNTwistCoordinate i
          (C₀.chart (BorderedWP.toMarkedClass rho)) t)).val.1 i =
        physicalLength ((f t).val.hom (E.axis i).deck) := by
  choose f hf using (C₀.physicalTwists rho i)
  refine ⟨f,fun t => ?_,fun t => ?_⟩
  · obtain ⟨A,h | ⟨S,_,h⟩⟩ := hf t
    · exact ⟨A,h.2⟩
    · exact ⟨A,cut_side_readout_of_nonseparatingTwistRelation S rho.val (f t).val A t h⟩
  · rw [←C₀.actualTwist _ _ _ _ (hf t)]
    change (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass (f t))))).val.1 i = _
    rw [C₀.chart.symm_apply_apply,C₁.actualLength]

/-- A genuine changed waist with the same marked slice preserves the
actual full positive-coordinate measure, including all common twists. -/
theorem measurable_physical_changed_cuff_preserves_marked_measure
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (i : Fin (pantsDimension g n))
    (hCommonLength : let H := C₀.chart.symm.trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}), (H p).val.1 j.val = p.val.1 j.val)
    (hCommonTwists : let H := C₀.chart.symm.trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
        H (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (H p) t)
    (x y z : Deck R.val)
    (hxy : x*y = (D.axis i).deck ∨ x*y = (D.axis i).deck⁻¹)
    (hyz : y*z = (E.axis i).deck ∨ y*z = (E.axis i).deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D.axis i) (D.sides i).left ∧
      z ∈ componentStabilizer (D.axis i) (D.sides i).right) ∨
      (y ∈ componentStabilizer (D.axis i) (D.sides i).right ∧
        z ∈ componentStabilizer (D.axis i) (D.sides i).left))
    (hSidesB : (y ∈ componentStabilizer (E.axis i) (E.sides i).left ∧
      x ∈ componentStabilizer (E.axis i) (E.sides i).right) ∨
      (y ∈ componentStabilizer (E.axis i) (E.sides i).right ∧
        x ∈ componentStabilizer (E.axis i) (E.sides i).left))
    (hAy : ¬ Commute (D.axis i).deck y) (hAz : ¬ Commute (D.axis i).deck z)
    (hBx : ¬ Commute (E.axis i).deck x) (hBy : ¬ Commute (E.axis i).deck y) :
    C₀.measure = C₁.measure := by
  let H := C₀.chart.symm.trans C₁.chart
  have hH : MeasurePreserving H (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
    refine coordinate_changed_cuff_measure_of_physical_reciprocity i H
      hCommonLength hCommonTwists ?_ ?_ ?_
    · intro p
      obtain ⟨rho,hr⟩ := measurable_physical_chart_representative C₀ p
      obtain ⟨f,hF,hRead⟩ := measurable_physical_twist_length_readout C₀ C₁ rho i
      obtain ⟨d,hd,hCont,hCrit⟩ := signed_separating_twist_crossed_length_fibre_regular
        (D.axis i) (D.sides i) rho (fun t => (f t).val) hF (E.axis i).deck y z hyz hSidesA hAy hAz
        (fun t => marked_reference_axis_is_axial (f t) l (E.axis i))
      rw [hr] at hRead
      exact ⟨d,fun t => (funext hRead).symm ▸ hd t,hCont,hCrit⟩
    · intro q
      obtain ⟨rho,hr⟩ := measurable_physical_chart_representative C₁ q
      obtain ⟨f,hF,hRead⟩ := measurable_physical_twist_length_readout C₁ C₀ rho i
      have hSides : (x ∈ componentStabilizer (E.axis i) (E.sides i).left ∧
          y ∈ componentStabilizer (E.axis i) (E.sides i).right) ∨
        (x ∈ componentStabilizer (E.axis i) (E.sides i).right ∧
          y ∈ componentStabilizer (E.axis i) (E.sides i).left) := by
        rcases hSidesB with h | h
        · exact Or.inr ⟨h.2,h.1⟩
        · exact Or.inl ⟨h.2,h.1⟩
      obtain ⟨d,hd,hCont,hCrit⟩ := signed_separating_twist_crossed_length_fibre_regular
        (E.axis i) (E.sides i) rho (fun t => (f t).val) hF (D.axis i).deck x y hxy hSides hBx hBy
        (fun t => marked_reference_axis_is_axial (f t) l (D.axis i))
      rw [hr] at hRead
      exact ⟨d,fun t => (funext hRead).symm ▸ hd t,hCont,hCrit⟩
    · intro p
      obtain ⟨rho,hr⟩ := measurable_physical_chart_representative C₀ p
      obtain ⟨f,hF,hReadA⟩ := measurable_physical_twist_length_readout C₀ C₁ rho i
      obtain ⟨k,hK,hReadB⟩ := measurable_physical_twist_length_readout C₁ C₀ rho i
      obtain ⟨A,hA⟩ := hF 0
      obtain ⟨B,hB⟩ := hK 0
      obtain ⟨d,e,hd,he,hAbs⟩ := actual_four_holed_signed_period_twist_length_absolute_reciprocity
        (D.sides i) (E.sides i) rho.val (fun t => (f t).val) (fun t => (k t).val)
        A B hA.1 hB.1 hF hK x y z hxy hyz hSidesA hSidesB
      have hh : H (C₀.chart (BorderedWP.toMarkedClass rho)) = C₁.chart (BorderedWP.toMarkedClass rho) := by
        change C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass rho))) = _
        rw [C₀.chart.symm_apply_apply]
      rw [hr] at hh hReadA
      rw [←hh] at hReadB
      exact ⟨d,e,(funext hReadA).symm ▸ hd,(funext hReadB).symm ▸ he,hAbs⟩
  have hComp : (C₁.chart.symm : PositiveFNDomain g n → BorderedWP.MarkedClass P L) ∘ H =
      C₀.chart.symm := by
    funext p
    change C₁.chart.symm (C₁.chart (C₀.chart.symm p)) = _
    exact C₁.chart.symm_apply_apply _
  rw [MeasurablePhysicalFNCoordinates.measure,MeasurablePhysicalFNCoordinates.measure,←hComp,
    ←Measure.map_map C₁.chart.symm.measurable H.measurable,hH.map_eq]

#print axioms MeasurablePhysicalFNCoordinates.measure_ofClassical
#print axioms measurable_physical_changed_cuff_preserves_marked_measure

end WP.V5.BoundaryRelabelProposal
