import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.Pieces
import Papers.WP.Proof.Geometry.ActualUniformCusps.Tails
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

def projectedPhysical (j:Fin C.atlas.count) (Y:ℝ) (p:ℝ×ℝ):OrbitSurface C.lift.group:=
  OrbitSurface.projection C.lift.group (C.atlas.scaling j • physicalPoint Y p)

lemma physicalPoint_upperPoint (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2):
    physicalPoint Y p=Cusps.upperPoint p.1 ⟨Y+p.2,hp⟩:=by
  unfold physicalPoint Cusps.upperPoint
  exact UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hp)

lemma uniformTail_physical (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (Y:ℝ)
    (p:ℝ×ℝ) (hp:p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<Y+p.2):
    uniformTail C j e he ⟨(p.1,Y+p.2),hp⟩=projectedPhysical C j Y p:=by
  have hpos:0<Y+p.2:=(uniform_height_pos e he).trans hp.2
  have heq:physicalPoint Y p=Cusps.upperPoint p.1 ⟨Y+p.2,hpos⟩:=physicalPoint_upperPoint Y p hpos
  change OrbitSurface.projection C.lift.group (C.atlas.scaling j •
    Cusps.upperPoint p.1 ⟨Y+p.2,hpos⟩)=_
  exact congrArg (fun z:ℍ=>OrbitSurface.projection C.lift.group (C.atlas.scaling j • z)) heq.symm

/-- Injectivity of the SAME source quotient chart is derived from the
actual Margulis cusp generator; it is never supplied as a wanted field. -/
lemma projectedPhysical_injOn (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (Y:ℝ) {s:Set (ℝ×ℝ)}
    (hs:∀p∈s,p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<Y+p.2):
    InjOn (projectedPhysical C j Y) s:=by
  intro p hp q hq heq
  have hpc:=hs p hp
  have hqc:=hs q hq
  have hc:=uniform_tail_injective C j e he hes
    ((uniformTail_physical C j e he Y p hpc).trans
      (heq.trans (uniformTail_physical C j e he Y q hqc).symm))
  have hx:=congrArg (fun z:Cusps.Cylinder (uniformHeight e)=>z.val.1) hc
  have hy:=congrArg (fun z:Cusps.Cylinder (uniformHeight e)=>z.val.2) hc
  exact Prod.ext hx (by dsimp at hy;linarith)

/-- Exact ALL Borel-piece area in the ORIGINAL actual quotient, with both
coordinate Jacobians and period ONE retained. No count/mean or density
estimate is inserted as a normal geometric premise. -/
theorem actual_area_image_physical (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (Y:ℝ) {s:Set (ℝ×ℝ)} (hs:MeasurableSet s)
    (hstrip:∀p∈s,p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<Y+p.2):
    OrbitSurface.area C.lift.group (projectedPhysical C j Y '' s)=
      ∫⁻p in s,ENNReal.ofReal (1/(Y+p.2)^2):=by
  have hpos:∀p∈s,0<Y+p.2:=fun p hp=>(uniform_height_pos e he).trans (hstrip p hp).2
  let f:ℝ×ℝ→ℍ:=fun p=>C.atlas.scaling j • physicalPoint Y p
  have hf:Measurable f:=(Homeomorph.smul (C.atlas.scaling j):ℍ≃ₜℍ).continuous.measurable.comp
    (physicalPoint_measurable Y)
  have hfi:InjOn f s:=by
    intro p hp q hq hh
    apply physicalPoint_injOn Y hpos hp hq
    exact (Homeomorph.smul (C.atlas.scaling j):ℍ≃ₜℍ).injective hh
  have ht:MeasurableSet (f '' s):=hs.image_of_measurable_injOn hf hfi
  have hproj:InjOn (OrbitSurface.projection C.lift.group) (f '' s):=by
    rintro z ⟨p,hp,rfl⟩ w ⟨q,hq,rfl⟩ hh
    have hpq:p=q:=projectedPhysical_injOn C j e he hes Y hstrip hp hq hh
    exact congrArg f hpq
  have harea:=OrbitSurface.area_image C.lift.group ht hproj
  have hi:OrbitSurface.projection C.lift.group '' (f '' s)=projectedPhysical C j Y '' s:=by
    rw [image_image]
    rfl
  rw [hi] at harea
  exact harea.trans (volume_image_framedPoint (C.atlas.scaling j) Y hs hpos)

end WP.V5.Spectral.CuspPhysicalArea
