import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodPath
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.CuspNoncollapse
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

/-! Entire old R-neighborhood of the original chosen cusp, including
the filled center, lies in one new-metric ball of uniform radius. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

theorem normInnerCut_lt_fillCut : normInnerCut < fillCut := by
  apply Real.sinh_lt_sinh.mp
  rw [normInnerCut,Real.sinh_arsinh]
  have hp : 0 < Real.sinh (1/8 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  change Real.sinh (1/8 : ℝ)/2 < Real.sinh (1/8 : ℝ)
  linarith

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The actual filled target cusp, through its closed horocycle, has
one source-independent upper bound for the original new path distance. -/
theorem actual_closed_cusp_filled_radius :
    ∃ D : ℝ, 0 < D ∧ ∀ (Gamma : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Gamma n),
      letI := C.discrete
      letI := C.free
      ∀ (j : Fin C.atlas.count) (p : OrbitSurface C.lift.group),
        p ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) →
        intrinsicEDist (actualWeight C) (newPoint C.lift.group (sourceCuspEquiv C j))
          (oldPoint C.lift.group p) ≤ ENNReal.ofReal D := by
  obtain ⟨m,M,hm,hM,hB⟩ := fixed_centerWeight_bounds
  let R := capRadius
  have hR : R < fillRadius := cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut
  refine ⟨Real.sqrt M*R,mul_pos (Real.sqrt_pos.mpr hM) capRadius_positive,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  intro j p hp
  let c := sourceCuspEquiv C j
  let q := newPoint C.lift.group c
  have hmemb : oldPoint C.lift.group p ∈
      oldPoint C.lift.group '' closure (cuspClassRegionAt C.lift.group normInnerCut c) ∪ {q} := by
    left
    refine ⟨p,?_,rfl⟩
    rwa [sourceCuspEquiv_region]
  rw [←range_closedCenterDisk_at_depth C.lift.group c normInnerCut normInnerCut_pos normInnerCut_lt_fillCut] at hmemb
  obtain ⟨z,hz⟩ := hmemb
  have hr : ‖z.val‖ ≤ R := z.property
  have hzq : (chartAt ℂ q).symm z.val = oldPoint C.lift.group p := by
    change (centerFilledChart C.lift.group c).symm z.val = _
    rw [centerFilledChart_symm_apply C.lift.group c z.val (hr.trans_lt hR)]
    exact hz
  have h0 : (chartAt ℂ q).symm 0 = q := by
    change (centerFilledChart C.lift.group c).symm 0 = _
    rw [centerFilledChart_symm_apply C.lift.group c 0]
    · simp [centerChart,q]
    · simpa only [norm_zero] using cuspDiskRadius_pos fillCut
  have hD (w : ℂ) (hw : ‖w-0‖ ≤ R) : w ∈ (chartAt ℂ q).target := by
    change w ∈ (centerFilledChart C.lift.group c).target
    rw [centerFilledChart_target]
    exact (by simpa only [sub_zero] using hw : ‖w‖ ≤ R).trans_lt hR
  have hW (w : ℂ) (hw : ‖w-0‖ ≤ R) : pointCoefficient C q w ≤ M :=
    (hB w ((by simpa only [sub_zero] using hw : ‖w‖ ≤ R).trans hR.le)).2
  have he := intrinsicEDist_le_straight_chart C q 0 z.val R M hD hW
    (by simpa only [sub_zero] using hr)
  rw [h0,hzq] at he
  exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hr)
    (Real.sqrt_nonneg _)))

/-- The actual Step 3 old-neighborhood comparison. The infimum in the
old source is measured from the original closed target cusp, and the
resulting bound applies also to its added center. -/
theorem actual_filled_old_neighborhood_radius (R : ℝ) (hR : 0 ≤ R) :
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ (Gamma : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Gamma n),
      letI := C.discrete
      letI := C.free
      ∀ (j : Fin C.atlas.count) (q : FilledPoint C.lift.group),
        q ∈ (oldPoint C.lift.group ''
          {p | infDist p (closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) ≤ R})
            ∪ {newPoint C.lift.group (sourceCuspEquiv C j)} →
        intrinsicEDist (actualWeight C) (newPoint C.lift.group (sourceCuspEquiv C j)) q <
          ENNReal.ofReal Rstar := by
  obtain ⟨D,hD,hall⟩ := actual_closed_cusp_filled_radius
  refine ⟨D+Real.exp R*R+1,by linarith [mul_nonneg (Real.exp_pos R).le hR],?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  intro j q hq
  let c := newPoint C.lift.group (sourceCuspEquiv C j)
  let S := closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))
  rcases hq with ⟨p,hp,rfl⟩ | hq
  · have hNon : S.Nonempty := by
      change (closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))).Nonempty
      rw [←uniform_tail_range C j normInnerCut normInnerCut_pos]
      let p : WP.V5.Task2.CriticalMoving.Cusps.Cylinder (uniformHeight normInnerCut) :=
        ⟨(0,uniformHeight normInnerCut+1),⟨le_rfl,zero_lt_one⟩,lt_add_one _⟩
      exact ⟨_,subset_closure (mem_range_self p)⟩
    obtain ⟨z,hz,hnear⟩ := (isClosed_closure : IsClosed S).exists_infDist_eq_dist hNon p
    have hd : dist z p ≤ R := by
      change infDist p S ≤ R at hp
      simpa only [dist_comm z p,←hnear] using hp
    have hcp := hall Gamma n C j z hz
    have hzp := actual_intrinsic_dist_from_closed_cusp C j z p hz
    have he := hzp.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (Real.exp_le_exp.mpr hd) hd dist_nonneg (Real.exp_pos R).le))
    let X := sourcePointed C c
    let M := sourceGeometry C c
    let : MetricSpace X := X.metric
    have hTri := dist_triangle (α:=X) c (oldPoint C.lift.group z) (oldPoint C.lift.group p)
    have hTri' := ENNReal.ofReal_le_ofReal hTri
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg,M.metric_eq,M.metric_eq,M.metric_eq] at hTri'
    apply (hTri'.trans (add_le_add hcp he)).trans_lt
    rw [←ENNReal.ofReal_add hD.le (mul_nonneg (Real.exp_pos R).le hR)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [mul_nonneg (Real.exp_pos R).le hR])).mpr
      (lt_add_one _)
  · obtain rfl : q=c := hq
    rw [intrinsicEDist_self]
    exact ENNReal.ofReal_pos.mpr (by linarith [mul_nonneg (Real.exp_pos R).le hR])

end WP.V5.Spectral.PlanarCutoffs
