import Papers.WP.Proof.Local.BorderedSource.JointSource

/-! The actual all-zero total face is precisely the original fixed
zero slice, with the same physical coordinates and the same WP measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

private def zeroRepresentationOfTotal (ρ : TotalRepresentation P univ) :
    BorderedWP.MarkedRepresentation P (fun _ => 0) :=
  ⟨ρ.val.2, all_zero_face ρ.val.1 ▸ ρ.property⟩

private def zeroMarkedClassOfTotal : TotalMarkedClass P univ →
    BorderedWP.MarkedClass P (fun _ => 0) :=
  Quot.lift (fun ρ => BorderedWP.toMarkedClass (zeroRepresentationOfTotal P ρ))
    (fun _ _ h => Quot.sound h.2)

/-- The actual marked slice inclusion is the original homeomorphism onto
the all-zero total face. -/
def actual_zeroMarkedSliceHomeomorph :
    BorderedWP.MarkedClass P (fun _ => 0) ≃ₜ TotalMarkedClass P univ where
  toFun := markedSlice P (zeroFace n)
  invFun := zeroMarkedClassOfTotal P
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quot.inductionOn x fun ρ => by
    apply congrArg (Quot.mk (@TotalConjugate R n P univ))
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (all_zero_face ρ.val.1).symm) rfl
  continuous_toFun := continuous_markedSlice P (zeroFace n)
  continuous_invFun := by
    apply continuous_quot_lift
    exact continuous_quot_mk.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def zeroFaceProdHomeomorph (X : Type*) [TopologicalSpace X] :
    X ≃ₜ LengthFace n univ × X where
  toFun x := (zeroFace n, x)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := Prod.ext (Subtype.ext (all_zero_face x.1).symm) rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- The original complete zero slice already determines the joint
WP source on the all-zero parameter face. -/
def actual_zero_jointBorderedTypeSource (D : ClassicalBorderedTypeSource S) :
    JointBorderedTypeSource D univ where
  chart := ((actual_zeroMarkedSliceHomeomorph S.referencePeripheral).symm.trans
    ((D.family.coordinates (fun _ => 0) (fun _ => le_rfl)).chart.trans
      (zeroFaceProdHomeomorph (n := n) (PositiveFNDomain g n)))).toMeasurableEquiv
  chart_slice L x := by
    have h : L = zeroFace n := Subtype.ext (all_zero_face L)
    subst L
    change (zeroFace n, (D.family.coordinates (fun _ => 0) (fun _ => le_rfl)).chart
      ((actual_zeroMarkedSliceHomeomorph S.referencePeripheral).symm
        ((actual_zeroMarkedSliceHomeomorph S.referencePeripheral) x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  measure_measurable := by
    let : Subsingleton (LengthFace n univ) := ⟨fun L L' =>
      Subtype.ext ((all_zero_face L).trans (all_zero_face L').symm)⟩
    exact Subsingleton.measurable

end WP.V5.Local.BorderedSource
