import Papers.WP.Proof.Geometry.ActualCuspDisk.Radial
import Papers.WP.Proof.Geometry.ActualCuspDisk.Planar
import Papers.WP.Proof.Geometry.ActualCuspDisk.Mass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.WP.Proof.Geometry.ActualUniformCusps.Atlas
import Papers.WP.Proof.Geometry.SingleCuspDeformation

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

lemma physical_cut_height (e:ℝ):cuspCutHeight 1 e=Real.log (uniformHeight e):=by
  unfold cuspCutHeight uniformHeight
  norm_num

/-- The physical y=Y+u coordinate in the actual period-one closed cusp. -/
def cuspPhysicalHeight (e:ℝ) (he:0<e):Ici (0:ℝ) ≃ₜ Ici (cuspCutHeight 1 e):=
  (physicalLogHeight (uniformHeight e) (uniform_height_pos e he)).trans
    (Homeomorph.setCongr (congrArg Ici (physical_cut_height e).symm))

/-- The actual original closed cusp, not a replacement topological cylinder,
is conformally filled at radius zero using the physical period-one radius. -/
def actualClosedCuspDisk (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4):
    closure (cuspRegion C.lift.group e (C.atlas.generator j)) ≃ₜ
      WP.Topology.PlanarPolarCylinder.PuncturedDisk:=
  (actualClosedTailHomeomorph C.lift.group (C.atlas.generator j)
    ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
    (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he hes).symm |>.trans
      (((Homeomorph.refl (AddCircle (1:ℝ))).prodCongr
        (cuspPhysicalHeight e he).symm).trans cuspPolarDisk)

/-- Literal actual source points in the physical conformal cusp chart. -/
def actualCuspPoint (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    closure (cuspRegion C.lift.group e (C.atlas.generator j)):=
  actualClosedTailHomeomorph C.lift.group (C.atlas.generator j)
    ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
    (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he hes
    (theta,cuspPhysicalHeight e he u)

lemma actual_disk_coordinate (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    actualClosedCuspDisk C j e he hes (actualCuspPoint C j e he hes theta u)=
      cuspPolarDisk (theta,u):=by
  simp [actualClosedCuspDisk,actualCuspPoint]

/-- Exact source radial scale, needed for the flat metric at the filled point. -/
lemma actual_disk_radius (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    ‖(actualClosedCuspDisk C j e he hes (actualCuspPoint C j e he hes theta u)).val‖=
      Real.exp (-2*Real.pi*u.val):=by
  rw [actual_disk_coordinate,cuspPolarDisk_norm]

/-- The real actual tail is the punctured disk interior; its original
horocycle is the disk boundary, so no end or boundary is silently removed. -/
lemma actualCuspPoint_mem_tail (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    (actualCuspPoint C j e he hes theta u).val∈
      cuspRegion C.lift.group e (C.atlas.generator j) ↔ 0<u.val:=by
  have hh : (actualCuspPoint C j e he hes theta u).val∈
      cuspRegion C.lift.group e (C.atlas.generator j) ↔
      cuspCutHeight 1 e < (cuspPhysicalHeight e he u).val :=
    actualClosedTailHomeomorph_mem C.lift.group (C.atlas.generator j)
      ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
      (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he hes
      (theta,cuspPhysicalHeight e he u)
  apply hh.trans
  change cuspCutHeight 1 e<Real.log (uniformHeight e+u.val) ↔ _
  rw [physical_cut_height]
  rw [Real.log_lt_log_iff (uniform_height_pos e he)
    (by linarith [uniform_height_pos e he,show 0≤u.val from u.property])]
  constructor <;> intro h <;> linarith

lemma source_cusp_circumference_small (e:ℝ) (hes:e≤1/4):2*Real.sinh e≤2*Real.pi:=by
  have he1:e≤1:=by linarith
  have hh:=Real.exp_le_exp.mpr he1
  have he:=Real.exp_one_lt_three
  have hs:2*Real.sinh e=Real.exp e-Real.exp (-e):=by rw [Real.sinh_eq];ring
  rw [hs]
  linarith [Real.exp_pos (-e),Real.pi_gt_three]

/-- Actual source fixed-disk construction, with all original cusp labels
and the physical radius retained. Smoothness/positive metric and mass are
produced, rather than requested as normal source fields. -/
theorem actual_cusp_fixed_smooth_disk (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4):
    ∃E:closure (cuspRegion C.lift.group e (C.atlas.generator j)) ≃ₜ
        WP.Topology.PlanarPolarCylinder.PuncturedDisk,
    ∃phi:ℂ→ℝ,
      (∀z:ℂ,‖z‖≤1→0<phi z ∧ ContDiffAt ℝ (⊤:ℕ∞) phi z) ∧
      (∀z:ℂ,‖z‖≤Real.exp (-4*Real.pi)→phi z=(2*Real.sinh e)^2/(2*Real.pi)^2) ∧
      (∀theta:AddCircle (1:ℝ),∀u:Ici (0:ℝ),
        ‖(E (actualCuspPoint C j e he hes theta u)).val‖=Real.exp (-2*Real.pi*u.val) ∧
        phi (E (actualCuspPoint C j e he hes theta u)).val*
          ((2*Real.pi)^2*‖(E (actualCuspPoint C j e he hes theta u)).val‖^2)=
            (density (2*Real.sinh e) u.val)^2) ∧
      MeasureTheory.IntegrableOn (fun u:ℝ=>(density (2*Real.sinh e) u)^2) (Ioi (0:ℝ)) ∧
      (∫u in Ioi (0:ℝ),(density (2*Real.sinh e) u)^2)≤4*Real.sinh e:=by
  have hb:0<2*Real.sinh e:=mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)
  obtain ⟨hi,ha⟩:=filled_cusp_area (2*Real.sinh e) hb (source_cusp_circumference_small e hes.le)
  refine ⟨actualClosedCuspDisk C j e he hes,diskFactor (2*Real.sinh e),?_,?_,?_,hi,?_⟩
  · intro z hz
    exact ⟨diskFactor_positive hb z,diskFactor_smooth_at hb hz⟩
  · intro z hz
    exact diskFactor_flat hb hz
  · intro theta u
    rw [actual_disk_coordinate]
    exact ⟨cuspPolarDisk_norm theta u,diskFactor_polar theta u⟩
  · nlinarith only [ha]

end WP.V5.Spectral.CuspDisk
