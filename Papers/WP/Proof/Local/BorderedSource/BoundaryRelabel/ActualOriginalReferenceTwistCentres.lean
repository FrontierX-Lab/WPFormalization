import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCuffLengthCentres
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceTotalWaistAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwistCentreContinuity
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedBorelLengths

/-! The original transverse cuff lengths calibrate joint physical FN charts
on every original marked boundary face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel.Axial

/-- Fixed actual transverse words give jointly continuous physical twist
centres and their signed covariance on one whole original length face. -/
theorem exists_actual_original_reference_twist_centre_times
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (Z : Set (Fin n)) :
    let I := Fin (pantsDimension g n)
    let X := TotalMarkedClass P Z
    ∃ (F : I → X × ℝ → X) (q : I → X → ℝ),
      (∀ i, Continuous (F i)) ∧
      (∀ i (L : LengthFace n Z) (ρ τ : BorderedWP.MarkedRepresentation P L.val) t,
        BorderedWP.PhysicalTwistRelation D i ρ τ t →
          F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
            markedSlice P L (BorderedWP.toMarkedClass τ)) ∧
      (∀ i, Continuous (q i)) ∧
      ∀ i j x t, q i (F j (x, t)) = q i x - if i = j then t else 0 := by
  classical
  obtain ⟨F, hF, _, hAdd, hCommute, _, hRead⟩ :=
    exists_actual_reference_total_physical_waist_actions l D Z
  obtain ⟨d, hSpectator, hActive, hAx⟩ :=
    original_reference_pants_has_fixed_twist_length_centres_and_axial D
  let I := Fin (pantsDimension g n)
  let X := TotalMarkedClass P Z
  let FF (i : I) (xt : X × ℝ) := F i xt.1 xt.2
  let length (i : I) := actual_totalMarkedWordLength P Z (d i)
  have hLength (i : I) : Continuous (length i) :=
    continuous_actual_totalMarkedWordLength P Z (d i) fun ρ =>
      hAx i (⟨ρ.val.2, ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)
  have hMoves (L : LengthFace n Z) (j : I) (ρ : BorderedWP.MarkedRepresentation P L.val)
      (t : ℝ) : ∃ τ : BorderedWP.MarkedRepresentation P L.val,
        BorderedWP.PhysicalTwistRelation D j ρ τ t := by
    obtain ⟨_, _, _, _, hExist, _⟩ :=
      original_bordered_joint_waist_action_of_retained_admissibility D j l
        (actual_reference_mixed_slice_retains_raw_physical_twist (L := L.val) D j)
    exact (hExist ρ t).imp fun _ h => h.1
  have hReadLength (i j : I) (L : LengthFace n Z)
      (ρ τ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ)
      (hTwist : BorderedWP.PhysicalTwistRelation D j ρ τ t) :
      length i (FF j (markedSlice P L (BorderedWP.toMarkedClass ρ), t)) =
        physicalLength (τ.val.hom (d i)) := by
    rw [show FF j (markedSlice P L (BorderedWP.toMarkedClass ρ), t) = _ from
      hRead L j ρ τ t hTwist]
    rfl
  have hPassive (i j : I) (x : X) (t : ℝ) (hij : i ≠ j) :
      length i (FF j (x, t)) = length i x := by
    obtain ⟨L, y, rfl⟩ := totalMarkedClass_exists_slice P Z x
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
    obtain ⟨τ, hτ⟩ := hMoves L j ρ t
    exact (hReadLength i j L ρ τ t hτ).trans (hSpectator i j hij ρ τ t hτ)
  have hCentre (i : I) (x : X) : ∃ q : ℝ,
      let f := fun t : ℝ => length i (FF i (x, t))
      StrictAntiOn f (Iic q) ∧ StrictMonoOn f (Ici q) := by
    obtain ⟨L, y, rfl⟩ := totalMarkedClass_exists_slice P Z x
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
    choose τ hτ using hMoves L i ρ
    have hProfile (t : ℝ) := hReadLength i i L ρ (τ t) t (hτ t)
    let f (t : ℝ) := length i (FF i (markedSlice P L (BorderedWP.toMarkedClass ρ), t))
    change ∃ q, StrictAntiOn f (Iic q) ∧ StrictMonoOn f (Ici q)
    rw [show f = fun t => physicalLength ((τ t).val.hom (d i)) from funext hProfile]
    exact hActive i ρ τ hτ
  obtain ⟨q, hq, hCov⟩ := continuous_transverse_twist_centres FF length hF hLength hAdd
    (fun i j x s t hij => hCommute j i (Ne.symm hij) x s t) hPassive hCentre
  exact ⟨FF, q, hF, fun i L ρ τ t h => hRead L i ρ τ t h, hq, hCov⟩

end WP.V5.Local.BorderedSource
