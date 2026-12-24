import Papers.WP.Proof.Geometry.ActualUniformCusps.Bands
import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.Angular

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

lemma source_tail_subset_of_height_le (j:Fin C.atlas.count) (ei eo:ℝ)
    (hi:0<ei) (ho:0<eo) (hheight:uniformHeight eo≤uniformHeight ei):
    cuspRegion C.lift.group ei (C.atlas.generator j) ⊆
      cuspRegion C.lift.group eo (C.atlas.generator j):=by
  rw [←uniform_tail_range C j ei hi,←uniform_tail_range C j eo ho]
  rintro x ⟨q,rfl⟩
  exact ⟨⟨q.val,q.property.1,hheight.trans_lt q.property.2⟩,rfl⟩

/-- The whole exterior annulus lies in the literal complement of ALL inner
source cusps. This uses actual primitive-label disjointness and actual outer
strip injectivity; no same-image or disjointness result is a field. -/
theorem physical_annulus_mem_core (j:Fin C.atlas.count) (ei eo Y:ℝ)
    (hi:0<ei) (ho:0<eo) (hoq:eo≤1/4) (hY:0<Y)
    (hinner:uniformHeight ei=Y) (houter:uniformHeight eo=Y/2)
    (p:ℝ×ℝ) (hp:p∈(Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0):
    projectedPhysical C j Y p∈uniformCore C ei hi:=by
  have hheight:uniformHeight eo≤uniformHeight ei:=by rw [hinner,houter];linarith
  have hpouter:p∈parameterStrip eo Y:=by
    exact ⟨hp.1,by rw [houter];linarith [hp.2.1]⟩
  have hxouter:projectedPhysical C j Y p∈cuspRegion C.lift.group eo (C.atlas.generator j):=by
    rw [←projected_strip_image C j eo ho Y]
    exact ⟨p,hpouter,rfl⟩
  change projectedPhysical C j Y p∉⋃k:Fin C.atlas.count,range (uniformTail C k ei hi)
  intro hx
  obtain ⟨k,hk⟩:=mem_iUnion.mp hx
  rw [uniform_tail_range] at hk
  have hkout:=source_tail_subset_of_height_le C k ei eo hi ho hheight hk
  have hkj:k=j:=by
    by_contra hne
    have hd:=uniform_tails_disjoint C eo ho hoq k j hne
    rw [uniform_tail_range,uniform_tail_range] at hd
    exact Set.disjoint_left.mp hd hkout hxouter
  subst k
  rw [←projected_strip_image C j ei hi Y] at hk
  obtain ⟨q,hq,hqeq⟩:=hk
  have hqouter:q∈parameterStrip eo Y:=⟨hq.1,hheight.trans_lt hq.2⟩
  have heq:q=p:=projectedPhysical_injOn C j eo ho hoq Y
    (s:=parameterStrip eo Y) (fun _ h=>h) hqouter hpouter hqeq
  have hqpos:0<q.2:=by have hh:=hq.2;rw [hinner] at hh;linarith
  rw [heq] at hqpos
  linarith [hp.2.2]

end WP.V5.Spectral.CuspAngularNorm
