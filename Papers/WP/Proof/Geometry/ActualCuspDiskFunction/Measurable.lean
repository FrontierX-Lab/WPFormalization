import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Function

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspDiskFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Borel measurability follows from the SAME closed punctured source
homeomorphism and measurable extension, including the original waist.
There is no unsupported continuity claim across the filled point. -/
theorem diskFunction_measurable (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:Measurable f):
    Measurable (diskFunction C j e he hes f):=by
  let E:=actualPositiveCuspDisk C j e he hes
  let F:WP.Topology.PlanarPolarCylinder.PuncturedDisk→ℂ:=fun w=>f (E.symm w).val
  have hF:Measurable F:=hf.comp
    (measurable_subtype_coe.comp E.symm.continuous.measurable)
  have hs:MeasurableSet {w:ℂ|‖w‖≤1 ∧ w≠0}:=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_singleton (0:ℂ)).compl
  have hm:=MeasurableEmbedding.subtype_coe hs
  have hmeas:=hm.measurable_extend hF (measurable_const:Measurable (fun _:ℂ=>(0:ℂ)))
  have heq:Function.extend (fun w:WP.Topology.PlanarPolarCylinder.PuncturedDisk=>w.val)
      F (fun _=>0)=diskFunction C j e he hes f:=by
    funext w
    by_cases hw:‖w‖≤1 ∧ w≠0
    · have hh:=Function.Injective.extend_apply
        (Subtype.val_injective:Function.Injective
          (fun w:WP.Topology.PlanarPolarCylinder.PuncturedDisk=>w.val)) F (fun _=>0) ⟨w,hw⟩
      simpa only [diskFunction,dite_eq_left hw] using hh
    · rw [Function.extend_apply' F (fun _=>0) w (by
        rintro ⟨q,hq⟩
        exact hw (hq ▸ q.property)),diskFunction,dite_eq_right hw]
  change Measurable (Function.extend
    (fun w:WP.Topology.PlanarPolarCylinder.PuncturedDisk=>w.val) F (fun _=>0)) at hmeas
  rw [heq] at hmeas
  exact hmeas

end WP.V5.Spectral.CuspDiskFunction
