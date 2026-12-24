import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativePositiveFNCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativeChartAssembly
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure

/-! Normalize the spectator twist origins against the genuine changed
waist while retaining the original positive lengths and each physical time. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (D : ReferencePants R P g) (i : Fin (pantsDimension g n))

local notation "X" => (BorderedWP.MarkedClass P L)
local notation "cl" => (BorderedWP.toMarkedClass (P := P) (L := L))
local notation "m" => (pantsDimension g n)

/-- The actual changed-waist chart and the commuting physical actions
supply a full measurable FN chart on the same original marked slice. -/
def original_relative_physical_FN_chart
    (C : X ≃ᵐ RelativePositiveFNCoordinates i)
    (F : Fin m → X → ℝ → X)
    (hMeasurable : Measurable fun z : X × ℝ => F i z.1 z.2)
    (hZero : ∀ x, F i x 0 = x)
    (hAdd : ∀ x t u, F i (F i x t) u = F i x (t+u))
    (hBase : ∀ x t, (C (F i x t)).1 = ((C x).1.1,(C x).1.2+t))
    (hComm : ∀ (j : {j // j ≠ i}) x t u, F i (F j.val x t) u = F j.val (F i x u) t)
    (hMove : ∀ (j : {j // j ≠ i}) x t, C (F j.val x t) =
      ((C x).1,Function.update (C x).2 j ((C x).2 j+t)))
    (hLength : ∀ rho : BorderedWP.MarkedRepresentation P L,
      ((C (cl rho)).1.1.1.val = fun j : {j // j ≠ i} =>
        physicalLength (rho.val.hom (D.axis j.val).deck)) ∧
      (C (cl rho)).1.1.2.val = physicalLength (rho.val.hom (D.axis i).deck))
    (hExists : ∀ (rho : BorderedWP.MarkedRepresentation P L) j t,
      ∃ tau : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation D j rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) j t,
      BorderedWP.PhysicalTwistRelation D j rho tau t → F j (cl rho) t = cl tau) :
    MeasurablePhysicalFNCoordinates D L := by
  classical
  let H := normalizeRelativeTwistChart C (F i) hMeasurable hZero hAdd hBase
  let E := relativePositiveFNCoordinates i
  let C' := H.trans E.symm
  refine ⟨C',hExists,?_,?_⟩
  · intro rho j
    have hc : E (C' (cl rho)) = H (cl rho) := E.apply_symm_apply _
    have h : (E (C' (cl rho))).1.1 = (C (cl rho)).1.1 := congrArg (fun y => y.1.1) hc
    by_cases hj : j = i
    · subst j
      have hi := congrArg (fun p : RelativePositiveLengths i => p.2.val) h
      exact hi.trans (hLength rho).2
    · have hi := congrArg (fun p : RelativePositiveLengths i => p.1.val ⟨j,hj⟩) h
      exact hi.trans (congrFun (hLength rho).1 ⟨j,hj⟩)
  · intro rho tau j t hTwist
    apply E.injective
    change E (E.symm (H (cl tau))) = E (borderedFNTwistCoordinate j (C' (cl rho)) t)
    rw [E.apply_symm_apply,←hRead rho tau j t hTwist]
    have hc : E (C' (cl rho)) = H (cl rho) := E.apply_symm_apply _
    by_cases h : j = i
    · subst j
      rw [relativePositiveFNCoordinates_twist,hc]
      exact normalizeRelativeTwistChart_waist C (F i) hMeasurable hZero hAdd hBase (cl rho) t
    · let j' : {j // j ≠ i} := ⟨j,h⟩
      change H (F j'.val (cl rho) t) = E (borderedFNTwistCoordinate j'.val (C' (cl rho)) t)
      rw [relativePositiveFNCoordinates_spectator,hc]
      apply normalizeRelativeTwistChart_spectator C (F i) hMeasurable hZero hAdd hBase
        (fun x => F j'.val x t) (fun q => Function.update q j' (q j'+t))
      · exact fun x u => hComm j' x t u
      · exact fun x => hMove j' x t

#print axioms original_relative_physical_FN_chart

end WP.V5.BoundaryRelabelProposal
