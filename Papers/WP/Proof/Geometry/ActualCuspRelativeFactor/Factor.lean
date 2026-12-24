import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Coordinate
import Papers.WP.Proof.Geometry.ActualCuspDisk.Density

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspDisk WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology

abbrev capCircumference : ℝ := 2*Real.sinh normInnerCut
lemma capCircumference_pos : 0 < capCircumference := by positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
lemma capCircumference_height : capCircumference * uniformHeight normInnerCut = 1 := by
  unfold capCircumference uniformHeight
  field_simp [(Real.sinh_pos_iff.mpr normInnerCut_pos).ne']

/-- The original smooth cap tensor divided by the original hyperbolic
tensor at ACTUAL height y. The original physical offset is y-Y, not y. -/
def heightRatio (y : ℝ) : ℝ :=
  (CuspDisk.density capCircumference (y-uniformHeight normInnerCut)*y)^2

lemma heightRatio_positive (y : ℝ) (hy : 0 < y) : 0 < heightRatio y :=
  sq_pos_of_pos (mul_pos (density_positive _ _) hy)

lemma heightRatio_eq_one (y : ℝ) (hy : 0 < y) (hle : y ≤ uniformHeight normInnerCut+1) :
    heightRatio y = 1 := by
  have hden : 1+capCircumference*(y-uniformHeight normInnerCut) = capCircumference*y := by
    nlinarith only [capCircumference_height]
  rw [heightRatio,CuspDisk.density_eq_old capCircumference_pos (by linarith)
    (by rw [hden];exact mul_pos capCircumference_pos hy),hden]
  have he : capCircumference/(capCircumference*y)*y = 1 := by
    field_simp [(Real.sinh_pos_iff.mpr normInnerCut_pos).ne',hy.ne']
  rw [he,one_pow]

lemma heightRatio_smoothAt (y : ℝ) (hy : 0 < y) :
    ContDiffAt ℝ (⊤:ℕ∞) heightRatio y := by
  have hden : 1+capCircumference*(y-uniformHeight normInnerCut) = capCircumference*y := by
    nlinarith only [capCircumference_height]
  exact (((density_smooth_at capCircumference _ (by simp only [id_eq];rw [hden];exact (mul_pos capCircumference_pos hy).ne')).comp y
    (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_id).pow 2

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Genuine actual-source multiplier, defined through the original cusp
height. All regularity/area assertions remain separately proved. -/
def relativeFactor (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group) : ℝ := by
  classical
  exact if hq : q ∈ outerRegion C j then heightRatio (outerCoordinate C j q hq).val.2 else 1

lemma relativeFactor_positive (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group) :
    0 < relativeFactor C j q := by
  classical
  by_cases hq : q ∈ outerRegion C j
  · rw [relativeFactor,dite_eq_left hq]
    exact heightRatio_positive _ ((uniform_height_pos outerCut outerCut_pos).trans
      (outerCoordinate C j q hq).property.2)
  · rw [relativeFactor,dite_eq_right hq]
    norm_num

lemma relativeFactor_heightPoint (j : Fin C.atlas.count) (theta : ℝ) (y : {y : ℝ // 0 < y})
    (hy : uniformHeight outerCut < y.val) :
    relativeFactor C j (heightPoint C j theta y) = heightRatio y.val := by
  have hq := heightPoint_mem_outer C j theta y hy
  rw [relativeFactor,dite_eq_left hq,outerCoordinate_height_point C j theta y hy hq]

/-- The cap is genuinely unchanged outside its original INNER closed
cusp. The quarter-tail selector is only a protected coordinate buffer. -/
lemma relativeFactor_eq_one_not_inner (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∉ cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) :
    relativeFactor C j q = 1 := by
  classical
  by_cases hout : q ∈ outerRegion C j
  · let p := outerCoordinate C j q hout
    have hle : p.val.2 ≤ uniformHeight normInnerCut := by
      by_contra h
      have hy : uniformHeight normInnerCut < p.val.2 := lt_of_not_ge h
      let r : Cusps.Cylinder (uniformHeight normInnerCut) := ⟨p.val,p.property.1,hy⟩
      have hr : uniformTail C j normInnerCut normInnerCut_pos r = q := outerCoordinate_spec C j q hout
      have hin : q ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j) := by
        rw [←uniform_tail_range C j normInnerCut normInnerCut_pos]
        exact ⟨r,hr⟩
      exact hq hin
    rw [relativeFactor,dite_eq_left hout]
    exact heightRatio_eq_one _ ((uniform_height_pos outerCut outerCut_pos).trans p.property.2) (by linarith)
  · rw [relativeFactor,dite_eq_right hout]

lemma relativeFactor_eq_one_off_inner (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∉ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    relativeFactor C j q = 1 := by
  classical
  by_cases hout : q ∈ outerRegion C j
  · let p := outerCoordinate C j q hout
    have hle : p.val.2 ≤ uniformHeight normInnerCut := by
      by_contra h
      have hy : uniformHeight normInnerCut < p.val.2 := lt_of_not_ge h
      let r : Cusps.Cylinder (uniformHeight normInnerCut) := ⟨p.val,p.property.1,hy⟩
      have hr : uniformTail C j normInnerCut normInnerCut_pos r = q := outerCoordinate_spec C j q hout
      have hin : q ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j) := by
        rw [←uniform_tail_range C j normInnerCut normInnerCut_pos]
        exact ⟨r,hr⟩
      exact hq (subset_closure hin)
    rw [relativeFactor,dite_eq_left hout]
    exact heightRatio_eq_one _ ((uniform_height_pos outerCut outerCut_pos).trans p.property.2) (by linarith)
  · rw [relativeFactor,dite_eq_right hout]

lemma relativeFactor_eventually_one_off_inner (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∉ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    relativeFactor C j =ᶠ[𝓝 q] (fun _ => 1) := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with p hp
  exact relativeFactor_eq_one_off_inner C j p hp
end WP.V5.Spectral.CuspRelative
