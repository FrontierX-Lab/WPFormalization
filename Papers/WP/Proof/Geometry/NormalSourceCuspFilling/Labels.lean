import Papers.WP.Proof.Geometry.ActualUniformCusps.Atlas
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.CoreEndsDictionary WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Reuse the SOLE complete actual peripheral/class dictionary. Original
atlas labels are kept; a numeric cardinality never substitutes for coverage. -/
def sourceCuspEquiv:Fin C.atlas.count ≃ ParabolicCuspClass C.lift.group:=
  C.labels.symm.trans (peripheralCuspEquiv Gamma C.lift C.peripheral)

lemma sourceCuspEquiv_generator (j:Fin C.atlas.count):
    sourceCuspEquiv C j=Quotient.mk (parabolicCuspSetoid C.lift.group)
      (⟨C.atlas.generator j,(generator_primitive C j).1,generator_abs_trace C j,
        (generator_primitive C j).2⟩:primitiveParabolics C.lift.group):=by
  change peripheralCuspClass Gamma C.lift C.peripheral (C.labels.symm j)=_
  apply congrArg (Quotient.mk (parabolicCuspSetoid C.lift.group))
  apply Subtype.ext
  apply C.lift.equivalence.injective
  simp only [peripheralPrimitive,peripheralLift,MulEquiv.apply_symm_apply]
  exact (generator_peripheral C j).symm

/-- The original actual class region is exactly the labelled source cusp,
for EVERY displacement depth, with both SL signs retained. -/
lemma sourceCuspEquiv_region (j:Fin C.atlas.count) (e:ℝ):
    cuspClassRegionAt C.lift.group e (sourceCuspEquiv C j)=
      cuspRegion C.lift.group e (C.atlas.generator j):=by
  rw [sourceCuspEquiv_generator,cuspClassRegionAt_mk]

end WP.V5.Spectral.SourceCuspFilling
