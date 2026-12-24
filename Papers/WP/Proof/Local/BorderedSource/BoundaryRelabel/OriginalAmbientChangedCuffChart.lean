import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalAmbientRelativeLocalCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativePhysicalFNChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualDisjointRetwistLength

/-! Assemble the original ambient positive FN chart after a genuine
local change, with the literal physical time at every retained cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  {D E : ReferencePants R P g} (i : Fin (pantsDimension g n))

local notation "M" => (BorderedWP.MarkedClass P L)
local notation "cl" => (BorderedWP.toMarkedClass (P := P) (L := L))
local notation "I" => {j // j ≠ i}
local notation "B" => {x : OtherCuffVector i // ∀ j, 0 < x j}

/-- The actual old and changed local reads give all physical fields of
the replacement ambient chart on the same original mixed slice. -/
theorem original_ambient_changed_cuff_chart_of_local_readout
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (hTrace : ∀ j : I, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    {Y : Type*} [MeasurableSpace Y]
    (outer : B → Y) (hOuter : Measurable outer)
    (changeWaist : Y × LocalWaistCoordinates ≃ᵐ Y × LocalWaistCoordinates)
    (hKeep : ∀ b v, (changeWaist (b,v)).1 = b)
    (localRead : M → LocalWaistCoordinates) (hMeasurable : Measurable localRead)
    (ε : ℝ) (hε : ε ≠ 0)
    (f : Fin (pantsDimension g n) → M → ℝ → M)
    (hExist : ∀ (rho : BorderedWP.MarkedRepresentation P L) j t,
      ∃ tau : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation E j rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) j t,
      BorderedWP.PhysicalTwistRelation E j rho tau t → f j (cl rho) t = cl tau)
    (hAction : Measurable fun x : M × ℝ => f i x.1 x.2)
    (hZero : ∀ x, f i x 0 = x) (hAdd : ∀ x s t, f i (f i x s) t = f i x (s+t))
    (hComm : ∀ (j : I) x t u, f i (f j.val x t) u = f j.val (f i x u) t) :
    let C := C₀.chart.trans (relativePositiveFNCoordinates i)
    let newRead x := (changeWaist (outer (C x).1.1.1,localRead x)).2
    (∀ x, (localRead x).1 = (C x).1.1.2) →
    (∀ s v t q d,
      (localRead (C.symm (((s,v),t+d),q))).2 = (localRead (C.symm (((s,v),t),q))).2+ε*d) →
    (∀ s v t (q : OtherCuffVector i) (j : I) d,
      (localRead (C.symm (((s,v),t),Function.update q j d))).2 = (localRead (C.symm (((s,v),t),q))).2) →
    (∀ rho : BorderedWP.MarkedRepresentation P L,
      (newRead (cl rho)).1.val = physicalLength (rho.val.hom (E.axis i).deck)) →
    (∀ x t, newRead (f i x t) = ((newRead x).1,(newRead x).2+t)) →
    Nonempty (MeasurablePhysicalFNCoordinates E L) := by
  intro C newRead hOldLength hOldWaist hSpectator hNewLength hNewTwist
  classical
  obtain ⟨C₁,hC₁⟩ := original_relative_local_chart_after_waist_change i C outer hOuter changeWaist hKeep
    localRead hMeasurable hOldLength ε hε hOldWaist hSpectator
  have hShared (j : I) := original_same_trace_measurable_chart_reads_physical_cuff l C₀ j.val j.val (hTrace j)
  have hSpectLength (rho : BorderedWP.MarkedRepresentation P L) (j : I) :
      (C (cl rho)).1.1.1.val j = physicalLength (rho.val.hom (E.axis j.val).deck) :=
    (hShared j).1 rho
  have hMove (j : I) (x : M) (t : ℝ) : C (f j.val x t) =
      ((C x).1,Function.update (C x).2 j ((C x).2 j+t)) := by
    obtain ⟨rho,rfl⟩ := Quot.exists_rep x
    obtain ⟨tau,hTau⟩ := hExist rho j.val t
    change C (f j.val (cl rho) t) = _
    rw [hRead rho tau j.val t hTau]
    change relativePositiveFNCoordinates i (C₀.chart (cl tau)) = _
    rw [(hShared j).2 rho tau t hTau]
    exact relativePositiveFNCoordinates_spectator i j _ t
  have hLocalMove (j : I) (x : M) (t : ℝ) : localRead (f j.val x t) = localRead x := by
    have hs := hMove j x t
    have hEq : C.symm ((C x).1,Function.update (C x).2 j ((C x).2 j+t)) = f j.val x t :=
      (congrArg C.symm hs.symm).trans (C.symm_apply_apply _)
    have h := hSpectator (C x).1.1.1 (C x).1.1.2 (C x).1.2 (C x).2 j ((C x).2 j+t)
    rw [hEq,C.symm_apply_apply] at h
    refine Prod.ext ?_ h
    rw [hOldLength,hOldLength,hs]
  have hRetainedLengths (x : M) (t : ℝ) : (C (f i x t)).1.1.1 = (C x).1.1.1 := by
    obtain ⟨rho,rfl⟩ := Quot.exists_rep x
    obtain ⟨tau,hTau⟩ := hExist rho i t
    change (C (f i (cl rho) t)).1.1.1 = (C (cl rho)).1.1.1
    rw [hRead rho tau i t hTau]
    apply Subtype.ext
    funext j
    rw [hSpectLength,hSpectLength]
    exact original_physical_twist_preserves_reference_cuff_length E i j.val rho tau t hTau
  have hNewMove (j : I) x t : C₁ (f j.val x t) =
      ((C₁ x).1,Function.update (C₁ x).2 j ((C₁ x).2 j+t)) := by
    have h := hMove j x t
    have hLocal := hLocalMove j x t
    have hP := hC₁ (f j.val x t)
    have hQ := hC₁ x
    rw [h,hLocal] at hP
    apply Prod.ext
    · apply Prod.ext
      · exact Prod.ext (hP.1.trans hQ.1.symm) (congrArg Prod.fst (hP.2.2.trans hQ.2.2.symm))
      · exact congrArg (fun p : LocalWaistCoordinates => p.2) (hP.2.2.trans hQ.2.2.symm)
    · rw [hP.2.1,hQ.2.1]
  have hBase x t : (C₁ (f i x t)).1 = ((C₁ x).1.1,(C₁ x).1.2+t) := by
    have h₁ := hC₁ (f i x t)
    have h₂ := hC₁ x
    have hNew : (((C₁ (f i x t)).1.1.2,(C₁ (f i x t)).1.2) : LocalWaistCoordinates) =
        ((C₁ x).1.1.2,(C₁ x).1.2+t) := by
      have ha : ((C₁ (f i x t)).1.1.2,(C₁ (f i x t)).1.2) = newRead (f i x t) := h₁.2.2
      have hb : ((C₁ x).1.1.2,(C₁ x).1.2) = newRead x := h₂.2.2
      rw [ha,hNewTwist,←hb]
    apply Prod.ext
    · exact Prod.ext ((h₁.1.trans (hRetainedLengths x t)).trans h₂.1.symm) (congrArg Prod.fst hNew)
    · exact congrArg (fun p : LocalWaistCoordinates => p.2) hNew
  have hLength (rho : BorderedWP.MarkedRepresentation P L) :
      (C₁ (cl rho)).1.1.1.val = (fun j : I => physicalLength (rho.val.hom (E.axis j.val).deck)) ∧
      (C₁ (cl rho)).1.1.2.val = physicalLength (rho.val.hom (E.axis i).deck) := by
    constructor
    · funext j
      exact (congrArg (fun p : B => p.val j) (hC₁ (cl rho)).1).trans (hSpectLength rho j)
    · exact (congrArg (fun p : LocalWaistCoordinates => p.1.val) (hC₁ (cl rho)).2.2).trans (hNewLength rho)
  exact ⟨original_relative_physical_FN_chart E i C₁ f hAction hZero hAdd hBase hComm hNewMove hLength hExist hRead⟩

#print axioms original_ambient_changed_cuff_chart_of_local_readout

end WP.V5.BoundaryRelabelProposal
