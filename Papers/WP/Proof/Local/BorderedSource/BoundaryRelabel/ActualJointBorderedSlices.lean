import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredJointFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCuffLengthCentres
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalPhysicalWaistAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwistCentreContinuity
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! The original transverse cuff lengths calibrate joint physical FN charts
on every actual boundary face of a single bordered WP source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel.Axial

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ}

private theorem physical_face_eq_zero_set {Z : Set (Fin n)} (L : LengthFace n Z) :
    {i | L.val i = 0} = Z := by
  ext i
  constructor
  · intro hi
    by_contra hn
    exact ((L.property i).2 hn).ne' hi
  · exact (L.property i).1

private def physical_face_of_nonnegative (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    LengthFace n {i | L i = 0} :=
  ⟨L, fun i => ⟨id, fun h => lt_of_le_of_ne (hL i) (Ne.symm h)⟩⟩

/-- Fixed actual transverse words give jointly continuous physical twist
centres and their signed covariance on one whole original length face. -/
theorem exists_actual_reference_twist_centre_times
    (W₀ : ClassicalWPSource B) (st : WP.Stable g n) (Z : Set (Fin n)) :
    let S := W₀.typeData g n st
    let P := S.referencePeripheral
    let I := Fin (pantsDimension g n)
    let X := TotalMarkedClass P Z
    ∃ (F : I → X × ℝ → X) (q : I → X → ℝ),
      (∀ i, Continuous (F i)) ∧
      (∀ i (L : LengthFace n Z) (ρ τ : BorderedWP.MarkedRepresentation P L.val) t,
        BorderedWP.PhysicalTwistRelation S.pants i ρ τ t →
          F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
            markedSlice P L (BorderedWP.toMarkedClass τ)) ∧
      (∀ i, Continuous (q i)) ∧
      ∀ i j x t, q i (F j (x, t)) = q i x - if i = j then t else 0 := by
  classical
  let S := W₀.typeData g n st
  let P := S.referencePeripheral
  let R := S.reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨F, hF, _, hAdd, hCommute, _, hRead⟩ :=
    exists_original_total_physical_commuting_waist_actions W₀ st l S.pants Z
  obtain ⟨d, hSpectator, hActive, hAx⟩ :=
    original_reference_pants_has_fixed_twist_length_centres_and_axial S.pants
  let I := Fin (pantsDimension g n)
  let X := TotalMarkedClass P Z
  let FF (i : I) (xt : X × ℝ) := F i xt.1 xt.2
  let length (i : I) := actual_totalMarkedWordLength P Z (d i)
  have hLength (i : I) : Continuous (length i) :=
    continuous_actual_totalMarkedWordLength P Z (d i) fun ρ =>
      hAx i (⟨ρ.val.2, ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)
  have hMoves (L : LengthFace n Z) (j : I) (ρ : BorderedWP.MarkedRepresentation P L.val)
      (t : ℝ) : ∃ τ : BorderedWP.MarkedRepresentation P L.val,
        BorderedWP.PhysicalTwistRelation S.pants j ρ τ t := by
    obtain ⟨f, _, _, _, hExist, _⟩ :=
      original_bordered_joint_physical_waist_action_native W₀ st S.pants j l (L := L.val)
    exact (hExist ρ t).imp fun _ h => h.1
  have hReadLength (i j : I) (L : LengthFace n Z)
      (ρ τ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ)
      (hTwist : BorderedWP.PhysicalTwistRelation S.pants j ρ τ t) :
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

private theorem exists_actual_centred_chart_of_reference_words
    (W₀ : ClassicalWPSource B) (st : WP.Stable g n)
    (D : ClassicalBorderedTypeSource (W₀.typeData g n st)) (Z : Set (Fin n)) :
    let S := W₀.typeData g n st
    let P := S.referencePeripheral
    ∃ (C : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates S.pants L.val)
      (e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n),
      ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
        e (markedSlice P L x) = (L, (C L).chart x) := by
  let S := W₀.typeData g n st
  let R := S.reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨F, q, _, hRead, hq, hCov⟩ := exists_actual_reference_twist_centre_times W₀ st Z
  obtain ⟨C, e, he, _⟩ := exists_actual_centred_joint_FN_chart D Z l q hq
    (actual_fixed_FN_twist_centres_coordinate_covariance D Z F hRead q (fun i j => hCov j i))
  exact ⟨C, e, he⟩

/-- The actual original fixed WP source admits one jointly measurable
choice of its physical FN coordinates on all boundary faces, preserving
its full original measure, moduli maps and all-zero coordinates. -/
theorem exists_actual_joint_bordereds_of_fixed_WP_source
    (W₀ : ClassicalWPSource B) (st : WP.Stable g n)
    (D : ClassicalBorderedTypeSource (W₀.typeData g n st)) :
    ∃ D' : ClassicalBorderedTypeSource (W₀.typeData g n st),
      (∀ L hL, D'.family.measure L hL = D.family.measure L hL ∧
        D'.toOriginal L hL = D.toOriginal L hL) ∧
      ∀ Z, Nonempty (JointBorderedTypeSource D' Z) := by
  classical
  let S := W₀.typeData g n st
  let P := S.referencePeripheral
  choose C e he using exists_actual_centred_chart_of_reference_words W₀ st D
  let coordinates (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
      BorderedWP.ClassicalFNCoordinates S.pants L :=
    if L = fun _ => 0 then D.family.coordinates L hL
    else C {i | L i = 0} (physical_face_of_nonnegative L hL)
  let D' := D.retargetSamePhysicalCuffs coordinates (fun x => by simp only [coordinates, ite_true])
  refine ⟨D', fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro Z
  by_cases hZ : Z = univ
  · subst Z
    exact ⟨actual_zero_jointBorderedTypeSource D'⟩
  apply exists_actual_jointBorderedTypeSource_of_measurable_chart_and_proper_action D' Z (e Z) ?_
    (actual_total_marking_properlyDiscontinuous P Z S.markingGroup)
  intro L x
  have hL : L.val ≠ fun _ => 0 := by
    intro h
    apply hZ
    rw [← physical_face_eq_zero_set L, h]
    simp
  have hCoord : coordinates L.val L.nonnegative = C Z L := by
    rw [show coordinates L.val L.nonnegative = _ from ite_eq_right hL]
    obtain ⟨L, h⟩ := L
    have hFace := physical_face_eq_zero_set (⟨L, h⟩ : LengthFace n Z)
    dsimp only at hFace
    subst Z
    rfl
  change e Z (markedSlice P L x) = (L, (coordinates L.val L.nonnegative).chart x)
  rw [hCoord]
  exact he Z L x

/-- Genuine fixed WP sources assemble into one varying-length family of
original WP kernels on every stable type and every actual boundary face. -/
theorem exists_actual_classicalBorderedSlices_of_fixed_WP_sources
    (W₀ : ClassicalWPSource B)
    (D : ∀ g n (st : WP.Stable g n), ClassicalBorderedTypeSource (W₀.typeData g n st)) :
    ∃ J : ClassicalBorderedSlices W₀, ∀ g n (st : WP.Stable g n) L hL,
      (J.typeSource g n st).family.measure L hL = (D g n st).family.measure L hL ∧
        (J.typeSource g n st).toOriginal L hL = (D g n st).toOriginal L hL := by
  classical
  choose J hJ hFaces using fun g n (st : WP.Stable g n) =>
    exists_actual_joint_bordereds_of_fixed_WP_source W₀ st (D g n st)
  exact ⟨⟨J, fun g n st Z => Classical.choice (hFaces g n st Z)⟩, hJ⟩

end WP.V5.Local.BorderedSource
