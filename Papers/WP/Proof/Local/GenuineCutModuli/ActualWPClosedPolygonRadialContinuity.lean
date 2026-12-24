import Mathlib.Topology.Constructions
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonRadialRetraction
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonDiskRadialContinuity

/-! The radial deformation is continuous on the actual punctured
polygon quotient, using the compact disk quotient map. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.CanonicalOrientableBoundary
open Set Metric _root_.Topology

/-- The point omitted from the actual marked polygon is its original center. -/
abbrev ActualClosedPuncturedPolygon (p : ℕ) :=
  {x : Model p 0 // x ≠ actualClosedPolygonCenter p}

theorem actualClosedPolygonRadial_continuousOn_puncture (p : ℕ) (hp : 1 ≤ p) :
    ContinuousOn (fun u : unitInterval × Model p 0 => actualClosedPolygonRadial p hp u.1 u.2)
      {u | u.2 ≠ actualClosedPolygonCenter p} := by
  let := orientable_quotient_t2 p 0 (.inl hp)
  let q (u : unitInterval × Complex.ClosedUnitDisc) : unitInterval × Model p 0 :=
    (u.1, Quot.mk (OrientableRel p 0) u.2)
  have hqCont : Continuous q := continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)
  have hqOnto : Function.Surjective q := by
    rintro ⟨t, x⟩
    induction x using Quot.ind with
    | _ z => exact ⟨(t, z), rfl⟩
  have hqQ : IsQuotientMap q := hqCont.isClosedMap.isQuotientMap hqCont hqOnto
  let U : Set (unitInterval × Model p 0) := {u | u.2 ≠ actualClosedPolygonCenter p}
  have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  let S := q ⁻¹' U
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hqQ.restrictPreimage_isOpen hU).continuous_iff.mpr
  change Continuous (fun u : S =>
    Quot.mk (OrientableRel p 0) (actualPolygonDiskRadial u.val.1 u.val.2))
  apply continuous_quot_mk.comp
  have hNZ (u : S) : u.val.2.val ≠ 0 := by
    intro he
    apply u.property
    change Quot.mk (OrientableRel p 0) u.val.2 = actualClosedPolygonCenter p
    exact congrArg (Quot.mk (OrientableRel p 0)) (Subtype.ext he)
  let lift (u : S) : {v : unitInterval × Complex.ClosedUnitDisc | v.2.val ≠ 0} :=
    ⟨u.val, hNZ u⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  exact (continuousOn_iff_continuous_domRestrict.mp actualPolygonDiskRadial_continuousOn).comp hLift

/-- The genuine deformation is a continuous map on the product of
the time interval and the original punctured polygon. -/
theorem actualClosedPolygonRadial_continuous_puncture (p : ℕ) (hp : 1 ≤ p) :
    Continuous (fun u : unitInterval × ActualClosedPuncturedPolygon p =>
      actualClosedPolygonRadial p hp u.1 u.2.val) := by
  let U : Set (unitInterval × Model p 0) := {u | u.2 ≠ actualClosedPolygonCenter p}
  let e (u : unitInterval × ActualClosedPuncturedPolygon p) : U :=
    ⟨(u.1, u.2.val), u.2.property⟩
  have he : Continuous e :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact (continuousOn_iff_continuous_domRestrict.mp
    (actualClosedPolygonRadial_continuousOn_puncture p hp)).comp he

end WP.Topology.CanonicalOrientableEuler
