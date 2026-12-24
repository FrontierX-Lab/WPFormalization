import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativePositiveFNCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalFourEndedRelativeJointChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeLocalChartCoordinates

/-! The original four-ended chart is pulled back along the actual
spectator lengths, retaining the ambient spectator phases before normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local.FN WP.V5.Local.Statements

variable {g n : ℕ} (i : Fin (pantsDimension g n))

private abbrev SpectatorLengths := {x : OtherCuffVector i // ∀ j, 0 < x j}

private def relativeLocalProduct : RelativePositiveFNCoordinates i ≃ᵐ
    (SpectatorLengths i × LocalWaistCoordinates) × OtherCuffVector i :=
  MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl _)

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- Calibrate the old local twist from the original ambient chart and
apply the genuine local move at the same specified boundary-length vector. -/
theorem original_relative_local_chart_after_waist_change
    (C₀ : X ≃ᵐ RelativePositiveFNCoordinates i)
    (outer : SpectatorLengths i → B) (hOuter : Measurable outer)
    (changeWaist : B × LocalWaistCoordinates ≃ᵐ B × LocalWaistCoordinates)
    (hKeep : ∀ b v, (changeWaist (b,v)).1 = b)
    (localRead : X → LocalWaistCoordinates) (hMeasurable : Measurable localRead)
    (hOldLength : ∀ x, (localRead x).1 = (C₀ x).1.1.2)
    (ε : ℝ) (hε : ε ≠ 0)
    (hOldWaist : ∀ s v t q d,
      (localRead (C₀.symm (((s,v),t+d),q))).2 =
        (localRead (C₀.symm (((s,v),t),q))).2+ε*d)
    (hSpectator : ∀ s v t (q : OtherCuffVector i) (j : {j // j ≠ i}) d,
      (localRead (C₀.symm (((s,v),t),Function.update q j d))).2 =
        (localRead (C₀.symm (((s,v),t),q))).2) :
    ∃ C : X ≃ᵐ RelativePositiveFNCoordinates i,
      ∀ x,
        (C x).1.1.1 = (C₀ x).1.1.1 ∧
        (C x).2 = (C₀ x).2 ∧
        ((C x).1.1.2,(C x).1.2) = (changeWaist (outer (C₀ x).1.1.1,localRead x)).2 := by
  classical
  let E := relativeLocalProduct i
  let C₀' := C₀.trans E
  let τ (p : (SpectatorLengths i × LocalWaistCoordinates) × OtherCuffVector i) : ℝ :=
    (localRead (C₀'.symm p)).2
  obtain ⟨c,hc,hRead⟩ := relative_twist_coordinate_is_length_shear τ
    (hMeasurable.comp C₀'.symm.measurable).snd ε hOldWaist hSpectator
  let F := assembleRelativeLocalChart (T := OtherCuffVector i) outer hOuter changeWaist hKeep c hc ε hε
  refine ⟨(C₀'.trans F).trans E.symm,fun x => ?_⟩
  let p := C₀ x
  have hRead' : ε*p.1.2+c (p.1.1.1,p.1.1.2) = (localRead x).2 := by
    have h := hRead p.1.1.1 p.1.1.2 p.1.2 p.2
    change (localRead (C₀'.symm (E p))).2 = _ at h
    rw [show C₀'.symm (E p) = x from C₀'.symm_apply_apply x] at h
    exact h.symm
  have hC : F (E p) = ((p.1.1.1,(changeWaist (outer p.1.1.1,localRead x)).2),p.2) := by
    change F ((p.1.1.1,(p.1.1.2,p.1.2)),p.2) = _
    rw [assembleRelativeLocalChart_apply,hRead']
    have h : (p.1.1.2,(localRead x).2) = localRead x := Prod.ext (hOldLength x).symm rfl
    rw [h]
  change (E.symm (F (E p))).1.1.1 = p.1.1.1 ∧ (E.symm (F (E p))).2 = p.2 ∧
    ((E.symm (F (E p))).1.1.2,(E.symm (F (E p))).1.2) =
      (changeWaist (outer p.1.1.1,localRead x)).2
  rw [hC]
  exact ⟨rfl,rfl,rfl⟩

#print axioms original_relative_local_chart_after_waist_change

end WP.V5.BoundaryRelabelProposal
