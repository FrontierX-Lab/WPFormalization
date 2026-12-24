import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.Projection

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicCusps Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Parameter coordinates retain the original half-open angular period ONE.
Y is only the origin of the physical affine height u=y-Y. -/
def parameterStrip (e Y:ℝ):Set (ℝ×ℝ):={p|p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<Y+p.2}

def parameterArea (Y:ℝ):Measure (ℝ×ℝ):=
  volume.withDensity (fun p=>ENNReal.ofReal (1/(Y+p.2)^2))

lemma parameterStrip_measurable (e Y:ℝ):MeasurableSet (parameterStrip e Y):=
  (measurableSet_Ico.preimage measurable_fst).inter
    (isOpen_lt continuous_const (continuous_const.add continuous_snd)).measurableSet

lemma projectedPhysical_measurable (j:Fin C.atlas.count) (Y:ℝ):
    Measurable (projectedPhysical C j Y):=
  (OrbitSurface.measurable_projection C.lift.group).comp
    ((Homeomorph.smul (C.atlas.scaling j):ℍ≃ₜℍ).continuous.measurable.comp
      (physicalPoint_measurable Y))

/-- The entire ORIGINAL cusp region, not a smaller window or a chosen cover. -/
lemma projected_strip_image (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (Y:ℝ):
    projectedPhysical C j Y '' parameterStrip e Y=
      cuspRegion C.lift.group e (C.atlas.generator j):=by
  rw [←uniform_tail_range C j e he]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨(p.1,Y+p.2),hp⟩,uniformTail_physical C j e he Y p hp⟩
  · rintro ⟨q,rfl⟩
    let p:ℝ×ℝ:=(q.val.1,q.val.2-Y)
    have hh:Y+p.2=q.val.2:=by dsimp [p];ring
    have hp:p∈parameterStrip e Y:=by
      change p.1∈Ico (0:ℝ) 1 ∧ uniformHeight e<Y+p.2
      rw [hh]
      exact q.property
    refine ⟨p,hp,?_⟩
    have hc:(⟨(p.1,Y+p.2),hp⟩:Cusps.Cylinder (uniformHeight e))=q:=
      Subtype.ext (Prod.ext rfl hh)
    have heq:=uniformTail_physical C j e he Y p hp
    rw [hc] at heq
    exact heq.symm

/-- Exact measure preservation onto the SAME actual full cusp, internally
using the proved actual-strip injectivity and exact physical Jacobian. -/
theorem physical_cusp_measurePreserving (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (Y:ℝ):MeasurePreserving (projectedPhysical C j Y)
      ((parameterArea Y).restrict (parameterStrip e Y))
      ((OrbitSurface.area C.lift.group).restrict (cuspRegion C.lift.group e (C.atlas.generator j))):=by
  have hf:=projectedPhysical_measurable C j Y
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hf ht,Measure.restrict_apply (hf ht),parameterArea,
    withDensity_apply _ ((hf ht).inter (parameterStrip_measurable e Y)),Measure.restrict_apply ht]
  have harea:=actual_area_image_physical C j e he hes Y
    ((hf ht).inter (parameterStrip_measurable e Y))
    (fun _ hp=>hp.2)
  have hi:projectedPhysical C j Y ''
      (projectedPhysical C j Y ⁻¹' t ∩ parameterStrip e Y)=
      t∩cuspRegion C.lift.group e (C.atlas.generator j):=by
    rw [←projected_strip_image C j e he Y]
    ext x
    constructor
    · rintro ⟨p,⟨hpt,hps⟩,rfl⟩
      exact ⟨hpt,⟨p,hps,rfl⟩⟩
    · rintro ⟨hxt,p,hps,hpx⟩
      refine ⟨p,⟨?_,hps⟩,hpx⟩
      change projectedPhysical C j Y p∈t
      exact hpx.symm ▸ hxt
  rw [hi] at harea
  exact harea.symm

/-- Full nonnegative integration, no assumed slice integrability, no
lost angular factor, and original cusp/outer-buffer origin Y arbitrary. -/
theorem actual_cusp_lintegral (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (Y:ℝ) (F:OrbitSurface C.lift.group→ℝ≥0∞) (hF:Measurable F):
    (∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),F x ∂OrbitSurface.area C.lift.group)=
      ∫⁻p in parameterStrip e Y,
        ENNReal.ofReal (1/(Y+p.2)^2)*F (projectedPhysical C j Y p):=by
  have hh:=(physical_cusp_measurePreserving C j e he hes Y).lintegral_comp hF
  have hd:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (1/(Y+p.2)^2)):=by fun_prop
  have hc:Measurable (fun p=>F (projectedPhysical C j Y p)):=hF.comp (projectedPhysical_measurable C j Y)
  change (∫⁻p in parameterStrip e Y,F (projectedPhysical C j Y p) ∂parameterArea Y)=_ at hh
  rw [parameterArea,setLIntegral_withDensity_eq_setLIntegral_mul volume hd hc (parameterStrip_measurable e Y)] at hh
  exact hh.symm

lemma physical_density_circumference (b u:ℝ) (hb:b≠0):
    1/(1/b+u)^2=b^2/(1+b*u)^2:=by
  have he:1/b+u=(1+b*u)/b:=by field_simp
  rw [he,div_pow,one_div_div]

/-- EXACT original b²/(1+bu)² cusp density, including arbitrary exterior
buffer origins. No omitted angular factor or tacit normalized area occurs. -/
theorem actual_cusp_lintegral_circumference (j:Fin C.atlas.count)
    (e:ℝ) (he:0<e) (hes:e≤1/4) (b:ℝ) (hb:0<b)
    (F:OrbitSurface C.lift.group→ℝ≥0∞) (hF:Measurable F):
    (∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),F x ∂OrbitSurface.area C.lift.group)=
      ∫⁻p in parameterStrip e (1/b),
        ENNReal.ofReal (b^2/(1+b*p.2)^2)*F (projectedPhysical C j (1/b) p):=by
  rw [actual_cusp_lintegral C j e he hes (1/b) F hF]
  apply setLIntegral_congr_fun (parameterStrip_measurable e (1/b))
  intro p _
  dsimp only
  rw [physical_density_circumference b p.2 hb.ne']

end WP.V5.Spectral.CuspPhysicalArea
