import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Frames
import Papers.WP.Proof.Geometry.ActualCuspDisk.DensityBound

/-! Exact pointwise control of the actual new length inflation at old
bounded distance from a target cusp. This retains every short collar
and avoids tracking potentially many exits along a minimizing path. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.RelativeCollar
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.UniformInjectivity WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.FermiCollar Axial Axial.Classification FreeLoops Set
open scoped UpperHalfPlane MatrixGroups

private theorem cap_circumference_le_two_pi : capCircumference ≤ 2*Real.pi := by
  rw [capCircumference,normInnerCut,Real.sinh_arsinh]
  have h := sinh_half_le_length (ell:=1/4) (by norm_num) (by norm_num)
  have hπ := Real.pi_gt_three
  norm_num at h
  linarith

private theorem heightRatio_le_one (y : ℝ) (hy : 0 < y) : heightRatio y ≤ 1 := by
  let Y := uniformHeight normInnerCut
  by_cases hl : y ≤ Y
  · rw [heightRatio_eq_one y hy (by linarith)]
  · have hu : 0 ≤ y-Y := sub_nonneg.mpr (le_of_not_ge hl)
    have h := CuspDisk.density_le_old capCircumference_pos cap_circumference_le_two_pi hu
    have hden : 1+capCircumference*(y-Y) = capCircumference*y := by
      have hc : capCircumference*Y=1 := capCircumference_height
      linarith
    rw [hden] at h
    have hEq : capCircumference/(capCircumference*y)*y = 1 := by
      have h := div_mul_cancel₀ capCircumference (mul_ne_zero capCircumference_pos.ne' hy.ne')
      calc
        _ = (capCircumference / (capCircumference*y)) * (capCircumference*y) / capCircumference := by
          field_simp [capCircumference_pos.ne']
        _ = 1 := by rw [h,div_self capCircumference_pos.ne']
    have hs : CuspDisk.density capCircumference (y-Y)*y ≤ 1 :=
      (mul_le_mul_of_nonneg_right h hy.le).trans_eq hEq
    have hp := (sq_le_sq₀ (mul_nonneg (CuspDisk.density_positive capCircumference (y-Y)).le hy.le)
      zero_le_one).mpr hs
    simpa only [heightRatio,one_pow] using hp

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Every ACTUAL cusp cap decreases length on the original punctured
region. The bound follows from the literal exponential cap and transition. -/
theorem actual_cap_factor_le_one (q : OrbitSurface C.lift.group) : capFactor C q ≤ 1 := by
  classical
  by_cases hin : ∃j, q ∈ outerRegion C j
  · obtain ⟨j,hj⟩ := hin
    rw [capFactor_eq_single C j q hj,CuspRelative.relativeFactor,dite_eq_left hj]
    apply heightRatio_le_one
    exact (uniform_height_pos outerCut outerCut_pos).trans (outerCoordinate C j q hj).property.2
  · rw [capFactor_eq_one C q (fun j hj => hin ⟨j,closed_inner_subset_outer C j (subset_closure hj)⟩)]

private theorem cusp_closure_outside_original_buffer (j : Fin C.atlas.count)
    {q : OrbitSurface C.lift.group}
    (hq : q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)))
    (c : Classes.Primitive C.lift.group) (hc : c ∈ sourceShortClasses C) :
    q ∉ classBufferedRegion C.lift.group c := by
  have hd := actual_short_buffer_cusp_disjoint C.lift.group c
    ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)
    (C.atlas.generator j) (generator_abs_trace C j) (generator_primitive C j).1 outerCut le_rfl
  apply (Set.disjoint_right.mp hd) _
  have ho := closed_inner_subset_outer C j hq
  change q ∈ range (uniformTail C j outerCut outerCut_pos) at ho
  rwa [uniform_tail_range] at ho

/-- In any lift of the original short collar, circumference at a point
whose old distance from an exterior start is at most D has the uniform
six-b lower bound with factor exp(-D). -/
private theorem buffer_inflation_near_exterior {z w : ℍ}
    (c : Classes.Primitive C.lift.group) (hc : c ∈ sourceShortClasses C)
    (hz : OrbitSurface.projection C.lift.group z ∉ classBufferedRegion C.lift.group c)
    (hw : OrbitSurface.projection C.lift.group w ∈ classBufferedRegion C.lift.group c) :
    Real.sqrt (oldModifiedFactor C (OrbitSurface.projection C.lift.group w)) ≤ Real.exp (dist z w) := by
  obtain ⟨p,hp,he⟩ := hw
  let ell := translationLength (classDeck C.lift.group c)
  let A := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  have hell : 0 < ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff C.lift.group _ _).mp he
  change (g:SL(2,ℝ)) • (A • fermiPoint p.1 (ell*p.2)) = w at hg
  let P : SL(2,ℝ) := (g:SL(2,ℝ))*A
  let e : (ℝ×ℝ) ≃ₜ ℍ := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul P)
  have hew : e p = w := by
    change P • fermiPoint p.1 (ell*p.2) = w
    simpa only [P,mul_smul] using hg
  have hrad (x : ℍ) : (e.symm x).1 = frameRadial P x := rfl
  have hz0 : 6*collarB ≤ oldFermiDensity ell (frameRadial P z) := by
    by_contra! h
    apply hz
    refine ⟨e.symm z,?_,?_⟩
    · change oldFermiDensity ell (e.symm z).1 ≤ 6*collarB
      rw [hrad]
      exact h.le
    · have hrep := e.apply_symm_apply z
      change P • fermiPoint (e.symm z).1 (ell*(e.symm z).2) = z at hrep
      change OrbitSurface.projection C.lift.group (A • fermiPoint (e.symm z).1 (ell*(e.symm z).2)) = _
      calc
        _ = OrbitSurface.projection C.lift.group ((g:SL(2,ℝ)) • (A • fermiPoint (e.symm z).1 (ell*(e.symm z).2))) :=
          (OrbitSurface.projection_smul C.lift.group g _).symm
        _ = _ := congrArg (OrbitSurface.projection C.lift.group) (by simpa only [P,mul_smul] using hrep)
  have hf := frame_circumference_dist_control P ell hell.le z w
  rw [←hrad w,e.symm_apply_eq.mpr hew.symm] at hf
  have h6 := hz0.trans hf
  have hActual := full_buffer_factor C c
    ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc) p.1 p.2 hp
  rw [he] at hActual
  rw [hActual,Real.sqrt_sq_eq_abs]
  let f := oldFermiDensity ell p.1
  have hF := inflated_density_bounds collarB f collarB_positive
  have hfpos : 0 < f := old_fermi_density_pos ell p.1 hell
  change |inflatedDensity collarB f/f| ≤ _
  rw [abs_of_nonneg (div_nonneg (hfpos.le.trans hF.2.1) hfpos.le)]
  apply (div_le_iff₀ hfpos).mpr
  rw [mul_comm]
  exact hF.2.2.trans (max_le
    ((show 5*collarB ≤ 6*collarB by linarith [collarB_positive]).trans h6)
    (le_mul_of_one_le_right hfpos.le (Real.one_le_exp (dist_nonneg))))

/-- The exact ORIGINAL modified length factor satisfies exp(old distance)
from the closure of any selected cusp. All actual collars are included. -/
theorem actual_modified_length_near_cusp (j : Fin C.atlas.count) (z w : ℍ)
    (hz : OrbitSurface.projection C.lift.group z ∈
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    Real.sqrt (oldModifiedFactor C (OrbitSurface.projection C.lift.group w)) ≤ Real.exp (dist z w) := by
  classical
  by_cases h : ∃c ∈ sourceShortClasses C,
      OrbitSurface.projection C.lift.group w ∈ classBufferedRegion C.lift.group c
  · obtain ⟨c,hc,hw⟩ := h
    exact buffer_inflation_near_exterior C c hc (cusp_closure_outside_original_buffer C j hz c hc) hw
  · unfold oldModifiedFactor
    rw [GlobalCollarFactor.globalFactor_eq_one_outside C _ (by simpa only [not_exists,not_and] using h),mul_one]
    exact ((Real.sqrt_le_sqrt (actual_cap_factor_le_one C _)).trans_eq Real.sqrt_one).trans
      (Real.one_le_exp dist_nonneg)

end WP.V5.Spectral.PlanarCutoffs
