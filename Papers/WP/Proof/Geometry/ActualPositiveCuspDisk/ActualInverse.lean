import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.QCoordinate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspDisk
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

lemma physical_cut_radius (e:ℝ) (he:0<e):
    Real.exp (-2*Real.pi*uniformHeight e)=cuspDiskRadius e:=by
  unfold uniformHeight cuspDiskRadius
  congr 1
  have hs:Real.sinh e≠0:=(Real.sinh_pos_iff.mpr he).ne'
  field_simp

def scaledDisk (e:ℝ) (w:WP.Topology.PlanarPolarCylinder.PuncturedDisk) (hw:‖w.val‖<1):
    PuncturedDisk (cuspDiskRadius e):=
  ⟨(cuspDiskRadius e:ℂ)*w.val,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (cuspDiskRadius_pos e).ne') w.property.2,
    by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cuspDiskRadius_pos e).le]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hw (cuspDiskRadius_pos e)⟩

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- ALL nonzero interior points of the positive source disk coincide with
the ORIGINAL analytic cusp inclusion, after the literal physical radius
rescaling. No same-genus inference or topological-holomorphic shortcut. -/
theorem positive_inverse_eq_analytic_inclusion (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (w:WP.Topology.PlanarPolarCylinder.PuncturedDisk) (hw:‖w.val‖<1):
    ((actualPositiveCuspDisk C j e he hes).symm w).val=
      cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
        (generator_signed_frame C j) one_ne_zero e he (scaledDisk e w hw):=by
  let E:=cuspPolarDisk.trans conjugateDisk
  obtain ⟨⟨theta,u⟩,hE⟩:=E.surjective w
  obtain ⟨theta,rfl⟩:=QuotientAddGroup.mk_surjective theta
  have hX:actualPositiveCuspDisk C j e he hes
      (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u)=w:=by
    change conjugateDisk (actualClosedCuspDisk C j e he hes
      (actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u))=w
    rw [actual_disk_coordinate]
    exact hE
  let z:=C.atlas.scaling j • physicalPoint (uniformHeight e) (theta,u.val)
  have hq:upstairsCuspQ (C.atlas.scaling j) 1 z=(scaledDisk e w hw).val:=by
    have hh:=actual_positive_disk_q_dictionary C j e he hes theta u
    rw [hX,physical_cut_radius e he] at hh
    exact hh.symm
  have hc:OrbitSurface.projection (Subgroup.zpowers (C.atlas.generator j:SL(2,ℝ))) z∈
      cyclicCusp (C.atlas.generator j) e:=by
    apply (cyclicCusp_iff_disk_radius (C.atlas.scaling j) (C.atlas.generator j) 1
      (generator_signed_frame C j) one_ne_zero e he _).mpr
    rw [parabolicDiskHomeomorph_projection,hq]
    exact (scaledDisk e w hw).property.2
  have hz:z∈displacementRegion (C.atlas.generator j) e:=
    (projection_mem_cyclicCusp (C.atlas.generator j) e z).mp hc
  have hscaled:cyclicCuspDiskHomeomorph (C.atlas.scaling j) (C.atlas.generator j) 1
      (generator_signed_frame C j) one_ne_zero e he
      ⟨OrbitSurface.projection (Subgroup.zpowers (C.atlas.generator j:SL(2,ℝ))) z,hc⟩=
      scaledDisk e w hw:=by
    apply Subtype.ext
    exact (cyclicCuspDiskHomeomorph_projection (C.atlas.scaling j) (C.atlas.generator j) 1
      (generator_signed_frame C j) one_ne_zero e he z hz).trans hq
  have hinv:(actualPositiveCuspDisk C j e he hes).symm w=
      actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u:=by
    rw [←hX,Homeomorph.symm_apply_apply]
  rw [hinv,actual_closed_cusp_point_physical,←hscaled]
  exact (cuspDiskInclusion_projection C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
    (generator_signed_frame C j) one_ne_zero e he z hz).symm

/-- Existing ORIGINAL analytic inverse germs now based at the genuine
positive-chart source point. This does not assert holomorphy of the old
negative-angle chart or infer analytic structure from a C0 equivalence. -/
theorem positive_disk_original_analytic_germs (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (w:WP.Topology.PlanarPolarCylinder.PuncturedDisk) (hw:‖w.val‖<1):
    ∃(f:ℂ→OrbitSurface C.lift.group)(g:OrbitSurface C.lift.group→ℂ),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (scaledDisk e w hw).val ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g ((actualPositiveCuspDisk C j e he hes).symm w).val ∧
      ∀ᶠv in nhds (scaledDisk e w hw).val,∀hv:v≠0 ∧ ‖v‖<cuspDiskRadius e,
        f v=cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
          (generator_signed_frame C j) one_ne_zero e he ⟨v,hv⟩ ∧
        g (cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
          (generator_signed_frame C j) one_ne_zero e he ⟨v,hv⟩)=v:=by
  rw [positive_inverse_eq_analytic_inclusion C j e he hes w hw]
  exact cuspDiskInclusion_bianalytic_germs C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
    (generator_signed_frame C j) one_ne_zero e he (scaledDisk e w hw)

end WP.V5.Spectral.PositiveCuspDisk
