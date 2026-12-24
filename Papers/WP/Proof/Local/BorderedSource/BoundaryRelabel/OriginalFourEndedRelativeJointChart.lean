import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.JointMarkedRelabelling
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Read the actual four-ended chart transition over the same physical
length face, with its unique real twist as the changed local coordinate. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.BorderedSource WP.V5.Local.Representation WP.V5.Local.WPSource

abbrev LocalWaistCoordinates := {v : ℝ // 0 < v} × ℝ

private def fourEndedWaist : Fin (pantsDimension 0 4) := ⟨0,by decide⟩

/-- Read the unique positive length and its physical real phase. -/
def fourEndedWaistCoordinates : PositiveFNDomain 0 4 ≃ᵐ LocalWaistCoordinates where
  toFun p := (⟨p.val.1 fourEndedWaist,p.property fourEndedWaist⟩,p.val.2 fourEndedWaist)
  invFun p := ⟨(fun _ => p.1.val,fun _ => p.2),fun _ => p.1.property⟩
  left_inv p := by
    have h (i : Fin (pantsDimension 0 4)) : i = fourEndedWaist := by
      apply Fin.ext
      have hi := i.isLt
      change i.val < 1 at hi
      change i.val = 0
      omega
    exact Subtype.ext (Prod.ext (funext fun i => congrArg p.val.1 (h i).symm)
      (funext fun i => congrArg p.val.2 (h i).symm))
  right_inv p := Prod.ext (Subtype.ext rfl) rfl
  measurable_toFun :=
    (Measurable.subtype_mk ((measurable_pi_apply fourEndedWaist).comp
      (measurable_fst.comp measurable_subtype_coe))).prodMk
        ((measurable_pi_apply fourEndedWaist).comp (measurable_snd.comp measurable_subtype_coe))
  measurable_invFun := Measurable.subtype_mk
    ((Measurable.of_eval fun _ => measurable_subtype_coe.comp measurable_fst).prodMk
      (Measurable.of_eval fun _ => measurable_snd))

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  (J : ClassicalBorderedSlices W) (hs : Stable 0 4) {Z : Set (Fin 4)}
  {σ : Equiv.Perm (Fin 4)}

local notation "P" => (W.typeData 0 4 hs).referencePeripheral
local notation "C" => (J.joint 0 4 hs Z)
local notation "C'" => (J.joint 0 4 hs (σ ⁻¹' Z))

/-- The original local move is a measurable equivalence over the same
literal physical lengths, even when its boundary permutation changes the face. -/
def originalFourEndedRelativeJointChart (r : PeripheralRelabelling P σ) :
    LengthFace 4 Z × LocalWaistCoordinates ≃ᵐ LengthFace 4 Z × LocalWaistCoordinates :=
  let f := (MeasurableEquiv.refl (LengthFace 4 Z)).prodCongr fourEndedWaistCoordinates
  (f.symm.trans (jointMarkedRelabelCoordinates P r (C).chart (C').chart)).trans f

/-- Its two fibre coordinates come from the same original fixed-length
marked relabelling, with the base restored to its physical order. -/
theorem originalFourEndedRelativeJointChart_apply (r : PeripheralRelabelling P σ)
    (L : LengthFace 4 Z) (x : WP.V5.Local.BorderedWP.MarkedClass P L.val) :
    let L' := relabelLengthFace σ L
    let B := (J.typeSource 0 4 hs).family
    originalFourEndedRelativeJointChart J hs r
      (L,fourEndedWaistCoordinates ((B.coordinates L.val L.nonnegative).chart x)) =
      (L,fourEndedWaistCoordinates ((B.coordinates L'.val L'.nonnegative).chart
        (r.markedHomeomorph P L.val x))) := by
  let B := (J.typeSource 0 4 hs).family
  let p := (B.coordinates L.val L.nonnegative).chart x
  have h : (C).chart.symm (L,p) = markedSlice P L x := by
    apply (C).chart.injective
    rw [(C).chart.apply_symm_apply,(C).chart_slice]
  change let y := (C').chart (totalMarkedRelabelHomeomorph P r
    ((C).chart.symm (L,fourEndedWaistCoordinates.symm (fourEndedWaistCoordinates p))))
    ((relabelLengthFace (Z := Z) σ).symm y.1,fourEndedWaistCoordinates y.2) = _
  rw [fourEndedWaistCoordinates.symm_apply_apply,h,totalMarkedRelabelHomeomorph_slice,(C').chart_slice]
  exact Prod.ext ((relabelLengthFace (Z := Z) σ).symm_apply_apply L) rfl

theorem originalFourEndedRelativeJointChart_preserves_base (r : PeripheralRelabelling P σ)
    (L : LengthFace 4 Z) (z : LocalWaistCoordinates) :
    (originalFourEndedRelativeJointChart J hs r (L,z)).1 = L := by
  let B := ((J.typeSource 0 4 hs).family.coordinates L.val L.nonnegative).chart
  have h := originalFourEndedRelativeJointChart_apply J hs r L (B.symm (fourEndedWaistCoordinates.symm z))
  change originalFourEndedRelativeJointChart J hs r
    (L,fourEndedWaistCoordinates (B (B.symm (fourEndedWaistCoordinates.symm z)))) = _ at h
  rw [B.apply_symm_apply,fourEndedWaistCoordinates.apply_symm_apply] at h
  exact congrArg Prod.fst h

#print axioms originalFourEndedRelativeJointChart_apply
#print axioms originalFourEndedRelativeJointChart_preserves_base

end WP.V5.BoundaryRelabelProposal
