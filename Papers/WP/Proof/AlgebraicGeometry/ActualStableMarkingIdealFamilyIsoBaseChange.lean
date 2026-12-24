import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicBaseChange
import Papers.WP.Proof.Geometry.ActualIntrinsicCommonFrameMatching
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! The original marking ideal compares around the actual Cartesian
square of an exact original marked-family isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B C : Scheme.{0}} {g n : ℕ} {F H : StableMarkedCurveFamily B g n} (f : C ⟶ B)

private abbrev inc {S : Scheme.{0}} (E : StableMarkedCurveFamily S g n) :=
  (actualStableMarkingDivisorIdeal E).subschemeι

private def onDivisor {S : Scheme.{0}} {E E' : StableMarkedCurveFamily S g n}
    (a : MarkedFamilyIso E.prestable.projection E'.prestable.projection
      E.prestable.marks E'.prestable.marks) :=
  (actualStableMarkingDivisor_familyIso a).hom ≫ pullback.snd a.iso.hom (inc E')

private theorem onDivisor_comm {S : Scheme.{0}} {E E' : StableMarkedCurveFamily S g n}
    (a : MarkedFamilyIso E.prestable.projection E'.prestable.projection
      E.prestable.marks E'.prestable.marks) :
    inc E ≫ a.iso.hom = onDivisor a ≫ inc E' := by
  let e := actualStableMarkingDivisor_familyIso a
  have h : e.hom ≫ pullback.fst a.iso.hom (inc E') = inc E :=
    actualStableMarkingDivisor_familyIso_fst a
  change inc E ≫ a.iso.hom = (e.hom ≫ pullback.snd a.iso.hom (inc E')) ≫ inc E'
  rw [← h, Category.assoc, Category.assoc, pullback.condition]

private abbrev F' := cartesianStableFamily F f
private abbrev H' := cartesianStableFamily H f
private abbrev pF := pullback.fst F.prestable.projection f
private abbrev pH := pullback.fst H.prestable.projection f

variable
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (a' : MarkedFamilyIso (H' (H := H) f).prestable.projection (F' (F := F) f).prestable.projection
    (H' (H := H) f).prestable.marks (F' (F := F) f).prestable.marks)
  (ha : a'.iso.hom ≫ pF (F := F) f = pH (H := H) f ≫ a.iso.hom)

set_option maxHeartbeats 700000 in
-- Compare the exact two original kernel paths using the same actual marking morphism.
/-- The affine-independent marking ideal comparisons commute around
the actual Cartesian square of a stable marked-family isomorphism. -/
theorem actualStableMarkingIdealModule_familyIso_baseChange :
    ((inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha).app
      (actualStableMarkingIdealModule F)).hom ≫
      (Scheme.Modules.pullback (pH (H := H) f)).map
        (actualStableMarkingIdealModule_familyIso a).hom ≫
        actualStableMarkingIdealModule_baseChangeMap H f =
    (Scheme.Modules.pullback a'.iso.hom).map (actualStableMarkingIdealModule_baseChangeMap F f) ≫
      (actualStableMarkingIdealModule_familyIso a').hom := by
  let i := inc F
  let j := inc H
  let I := inc (F' (F := F) f)
  let J := inc (H' (H := H) f)
  let p := a.iso.hom
  let t := pH (H := H) f
  let r := pF (F := F) f
  let s := a'.iso.hom
  let u := onDivisor a
  let v := actualStableMarkingDivisor_baseChangeMap H f
  let w := actualStableMarkingDivisor_baseChangeMap F f
  let z := onDivisor a'
  have hu : j ≫ p = u ≫ i := onDivisor_comm a
  have hv : J ≫ t = v ≫ j := (actualStableMarkingDivisor_baseChange_isPullback H f).w
  have hw : I ≫ r = w ≫ i := (actualStableMarkingDivisor_baseChange_isPullback F f).w
  have hz : J ≫ s = z ≫ I := onDivisor_comm a'
  have hq : z ≫ w = v ≫ u := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, ← hw, ← hu, ← Category.assoc z, ← Category.assoc v,
      ← hz, ← hv, Category.assoc, Category.assoc, ha]
  let h := compositeSquare i j J p u hu t v hv
  let M := ideal i
  let A := (Scheme.Modules.pullbackComp s r).app M
  let B := (Scheme.Modules.pullbackCongr ha).app M
  let C' := (Scheme.Modules.pullbackComp t p).app M
  let l := (Scheme.Modules.pullback t).map (beta i j p u hu) ≫ beta j J t v hv
  let r' := (Scheme.Modules.pullback s).map (beta i I r w hw) ≫ beta I J s z hz
  have hl : C'.inv ≫ l = beta i J (t ≫ p) (v ≫ u) h :=
    beta_comp i j J p u hu t v hv
  have hr : A.inv ≫ r' = B.hom ≫ beta i J (t ≫ p) (v ≫ u) h :=
    kernelPath_comp i I J r w hw s z hz _ _ ha hq h
  change (A ≪≫ B ≪≫ C'.symm).hom ≫ l = r'
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hl, ← hr, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
