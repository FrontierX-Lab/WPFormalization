import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Option
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack

/-! Natural finite-cell Borel structure on the SAME decoded angle trees,
transported through the already proved exact native packing equivalence. -/
noncomputable section
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry ComponentPruning Common

instance angleTreeMeasurableSpace : MeasurableSpace AngleTree :=
  MeasurableSpace.comap packAngleTree inferInstance

def angleTreeMeasurableEquiv : AngleTree ≃ᵐ FiniteTree where
  toEquiv := angleTreeEquiv
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    rw [measurable_comap_iff]
    change Measurable (fun t : FiniteTree => packAngleTree (decode t.1 t.2))
    have he : (fun t : FiniteTree => packAngleTree (decode t.1 t.2)) = id := by
      funext t
      cases t with
      | mk s x => exact pack_decode s x
    rw [he]
    exact measurable_id

@[fun_prop] theorem measurable_decode : Measurable (fun t : FiniteTree => decode t.1 t.2) :=
  angleTreeMeasurableEquiv.symm.measurable

theorem measurable_angleTree_iff {A : Type*} [MeasurableSpace A] (f : AngleTree → A) :
    Measurable f ↔ ∀s : Shape,Measurable (fun x : Coordinates s => f (decode s x)) := by
  constructor
  · intro hf s
    exact hf.comp (measurable_decode.comp (WP.V5.BC.measurable_sigma_inclusion s))
  · intro hf
    apply angleTreeMeasurableEquiv.symm.measurable_comp_iff.mp
    exact WP.V5.BC.measurable_sigma_sections _ hf

@[fun_prop] theorem measurable_treeAngles : Measurable (fun t : AngleTree =>
    match t with | .nil => none | .node ab _ _ => some ab) := by
  apply (measurable_angleTree_iff _).mpr
  intro s
  cases s with
  | nil => exact measurable_const
  | node u l r =>
    cases u
    exact measurable_some.comp (WP.V5.BC.measurable_firstAngles l r)

end WP.V5.Brownian.BC.CodeCoordinates
