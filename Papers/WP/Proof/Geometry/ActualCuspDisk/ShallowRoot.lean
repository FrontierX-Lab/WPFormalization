import Papers.WP.Proof.Geometry.ActualCuspDisk.PhysicalExcision
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootDomination
import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.PhysicalPoint

/-! The vertical move from an old root at depth at most τ to the
actual original core costs at most τ in the old surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem cap_cut_lt_quarter : normInnerCut < (1/4 : ℝ) :=
  normInnerCut_lt_fillCut.trans (by norm_num [fillCut])

/-- The actual point on the old boundary with the selected angle. -/
def actualCapBoundaryPoint (j : Fin C.atlas.count) (θ : ℝ) : OrbitSurface C.lift.group :=
  (actualCuspPoint C j normInnerCut normInnerCut_pos cap_cut_lt_quarter
    (θ : AddCircle (1 : ℝ)) ⟨0,by simp⟩).val

theorem actualCapBoundaryPoint_closed (j : Fin C.atlas.count) (θ : ℝ) :
    actualCapBoundaryPoint C j θ ∈
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) :=
  (actualCuspPoint C j normInnerCut normInnerCut_pos cap_cut_lt_quarter
    (θ : AddCircle (1 : ℝ)) ⟨0,by simp⟩).property

theorem actualCapBoundaryPoint_outside (j : Fin C.atlas.count) (θ : ℝ) :
    ∀ i, oldPoint C.lift.group (actualCapBoundaryPoint C j θ) ∉ filledCapInteriorSet C i := by
  intro i hi
  have hIn := (oldPoint_mem_filledCapInterior_iff C i (actualCapBoundaryPoint C j θ)).mp hi
  by_cases hEq : i = j
  · subst i
    exact (lt_irrefl (0 : ℝ)) ((actualCuspPoint_mem_tail C j normInnerCut normInnerCut_pos
      cap_cut_lt_quarter (θ : AddCircle (1 : ℝ)) ⟨0,by simp⟩).mp hIn)
  · have hi : oldPoint C.lift.group (actualCapBoundaryPoint C j θ) ∈
        n1ClosedFilledCuspDisk C i := Or.inl ⟨_,subset_closure hIn,rfl⟩
    have hj : oldPoint C.lift.group (actualCapBoundaryPoint C j θ) ∈
        n1ClosedFilledCuspDisk C j := Or.inl ⟨_,actualCapBoundaryPoint_closed C j θ,rfl⟩
    exact Set.disjoint_left.mp (n1ClosedFilledCuspDisk_disjoint C hEq) hi hj

/-- The original depth cut gives an actual old core point at distance
at most τ, lying in the same physical closed cap if a move is needed. -/
theorem actual_shallow_old_root_has_core_point (p : OrbitSurface C.lift.group) {τ : ℝ}
    (hτ : 0 ≤ τ) (hp : p ∈ rootDepthCore C τ) :
    ∃ q : OrbitSurface C.lift.group,
      (∀ i, oldPoint C.lift.group q ∉ filledCapInteriorSet C i) ∧
      dist p q ≤ τ ∧ (q = p ∨ ∃ j,
        p ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) ∧
        q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) := by
  by_cases hCap : ∃ j, p ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j)
  · obtain ⟨j,hj⟩ := hCap
    have hpClosed := subset_closure hj
    let Y := uniformHeight normInnerCut
    have hY : 0 < Y := uniform_height_pos _ normInnerCut_pos
    rw [← projected_strip_image C j normInnerCut normInnerCut_pos Y] at hj
    obtain ⟨z,hz,rfl⟩ := hj
    have hz₀ : Y < Y + z.2 := hz.2
    have hCut : Y + z.2 ≤ uniformHeight (rootDepthParameter τ) := by
      apply le_of_not_gt
      intro h
      have hh : projectedPhysical C j Y z ∈
          cuspRegion C.lift.group (rootDepthParameter τ) (C.atlas.generator j) := by
        rw [← projected_strip_image C j _ (root_depth_parameter_pos τ) Y]
        exact mem_image_of_mem _ ⟨hz.1,h⟩
      apply hp
      apply mem_iUnion.mpr
      exact ⟨j,(uniform_tail_range C j _ (root_depth_parameter_pos τ)).symm ▸ hh⟩
    let q := actualCapBoundaryPoint C j z.1
    refine ⟨q,actualCapBoundaryPoint_outside C j z.1,?_,
      Or.inr ⟨j,hpClosed,actualCapBoundaryPoint_closed C j z.1⟩⟩
    have hQ : q = projectedPhysical C j Y (z.1,0) :=
      actual_closed_cusp_point_physical C j normInnerCut normInnerCut_pos cap_cut_lt_quarter
        z.1 ⟨0,by simp⟩
    rw [hQ]
    let P := C.atlas.scaling j
    let a := Cusps.upperPoint z.1 ⟨Y + z.2,hY.trans hz₀⟩
    let b := Cusps.upperPoint z.1 ⟨Y,hY⟩
    have ha : physicalPoint Y z = a := physicalPoint_upperPoint _ _ (hY.trans hz₀)
    have hb : physicalPoint Y (z.1,0) = b := by
      simpa only [Prod.snd,add_zero] using physicalPoint_upperPoint Y (z.1,0) (by simpa using hY)
    unfold projectedPhysical
    rw [ha,hb]
    apply (OrbitSurface.dist_projection_le C.lift.group (P • a) (P • b)).trans
    have hRe : a.re = b.re := by simp [a,b,Cusps.upperPoint]
    rw [(isometry_smul ℍ P).dist_eq a b, UpperHalfPlane.dist_of_re_eq hRe, Real.dist_eq]
    have haIm : a.im = Y + z.2 := by simp [a,Cusps.upperPoint]
    have hbIm : b.im = Y := by simp [b,Cusps.upperPoint]
    rw [haIm,hbIm]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hY hz₀.le))]
    have hLog := Real.log_le_log (hY.trans hz₀) hCut
    rw [root_depth_height,Real.log_mul hY.ne' (Real.exp_pos τ).ne',Real.log_exp] at hLog
    linarith
  · refine ⟨p,?_,by simpa only [dist_self] using hτ,Or.inl rfl⟩
    intro j hj
    exact hCap ⟨j,(oldPoint_mem_filledCapInterior_iff C j p).mp hj⟩

end WP.V5.Spectral.CuspDisk
