import Papers.WP.Proof.Geometry.ActualCylinderCompact.GlobalCoordinates
import Papers.WP.Proof.Geometry.ActualCylinderWaistCalibration.RadialError
import Papers.WP.Proof.Geometry.PeriodicCutoffs.Weight

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition

/-- Actual fixed period partition times the actual radial cutoff. -/
def cylinderTest (L R:ℝ):ℂ → ℝ:=waistCutoff R (periodWeight L)

/-- Image of a TRUE compact rectangle under the global inverse chart. -/
def cylinderTestCompact (L R:ℝ):Set ℂ:=
  UpperHalfPlane.coe '' (globalCoordinates.symm '' (Icc (-L) L ×ˢ Icc (-2*R) (2*R)))

theorem cylinderTestCompact_isCompact (L R:ℝ):IsCompact (cylinderTestCompact L R):=
  ((isCompact_Icc.prod isCompact_Icc).image globalCoordinates.symm.continuous).image
    UpperHalfPlane.continuous_coe

theorem cylinderTestCompact_positive (L R:ℝ):
    cylinderTestCompact L R⊆{w:ℂ|0<w.im}:=by
  rintro w ⟨z,_hz,rfl⟩
  exact z.im_pos

/-- Support control follows from both literal scalar tests and the global
inverse laws. No compactness/positive-buffer property is supplied as data. -/
theorem cylinderTest_support_compact (L R:ℝ) (hL:0<L) (hR:0<R):
    Function.support (cylinderTest L R)⊆cylinderTestCompact L R:=by
  intro w hw
  change waistCutoff R (periodWeight L) w≠0 at hw
  have hy:0<w.im:=by
    by_contra hn
    exact hw (by simp [waistCutoff,hn])
  have hmul:periodWeight L (waistTime w)*radialCutoff (waistRadius w/R)≠0:=by
    simpa only [waistCutoff,ite_eq_left hy] using hw
  have hp:periodWeight L (waistTime w)≠0:=left_ne_zero_of_mul hmul
  have hk:radialCutoff (waistRadius w/R)≠0:=right_ne_zero_of_mul hmul
  have ht:waistTime w∈Icc (-L) L:=by
    constructor
    · by_contra hn
      exact hp (periodWeight_zero_left L _ hL (by linarith))
    · by_contra hn
      exact hp (periodWeight_zero_right L _ hL (by linarith))
  have hr:waistRadius w∈Icc (-2*R) (2*R):=by
    have hlt:|waistRadius w/R|<2:=lt_of_not_ge (fun hn=>hk (radialCutoff_zero hn))
    rw [abs_div,abs_of_pos hR] at hlt
    have hab:|waistRadius w|≤2*R:=((div_lt_iff₀ hR).mp hlt).le
    exact ⟨by linarith [(abs_le.mp hab).1],(abs_le.mp hab).2⟩
  let z:ℍ:=⟨w,hy⟩
  refine ⟨z,⟨globalCoordinates z,?_,globalCoordinates.symm_apply_apply z⟩,rfl⟩
  change (globalCoordinates z).1∈Icc (-L) L ∧ (globalCoordinates z).2∈Icc (-2*R) (2*R)
  rw [globalCoordinates_fst,globalCoordinates_snd]
  exact ⟨ht,hr⟩

theorem cylinderTest_tsupport_compact (L R:ℝ) (hL:0<L) (hR:0<R):
    tsupport (cylinderTest L R)⊆cylinderTestCompact L R:=
  closure_minimal (cylinderTest_support_compact L R hL hR) (cylinderTestCompact_isCompact L R).isClosed

theorem cylinderTest_hasCompactSupport (L R:ℝ) (hL:0<L) (hR:0<R):
    HasCompactSupport (cylinderTest L R):=
  (cylinderTestCompact_isCompact L R).of_isClosed_subset isClosed_closure
    (cylinderTest_tsupport_compact L R hL hR)

theorem cylinderTest_tsupport_positive (L R:ℝ) (hL:0<L) (hR:0<R):
    tsupport (cylinderTest L R)⊆{w:ℂ|0<w.im}:=
  (cylinderTest_tsupport_compact L R hL hR).trans (cylinderTestCompact_positive L R)

/-- Actual globally C-infinity test, including the real axis and lower
half-plane. The proof uses the actual compact positive support, not an
impossible compact analytic test hypothesis. -/
theorem cylinderTest_contDiff (L R:ℝ) (hL:0<L) (hR:0<R):
    ContDiff ℝ (⊤:ℕ∞) (cylinderTest L R):=by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw:0<w.im
  · have hh:ContDiffAt ℝ (⊤:ℕ∞)
        (fun z:ℂ=>periodWeight L (waistTime z)*radialCutoff (waistRadius z/R)) w:=
      ((periodWeight_contDiff L).contDiffAt.comp w (waistTime_contDiffAt w hw)).mul
        (radialCutoff_contDiff.contDiffAt.comp w ((waistRadius_contDiffAt w hw).div_const R))
    apply hh.congr_of_eventuallyEq
    filter_upwards [(Complex.continuous_im.tendsto w).eventually (Ioi_mem_nhds hw)] with v hv
    exact ite_eq_left hv
  · have hn:w∉tsupport (cylinderTest L R):=fun hm=>hw (cylinderTest_tsupport_positive L R hL hR hm)
    exact (contDiffAt_const : ContDiffAt ℝ (⊤:ℕ∞) (fun _ : ℂ=>(0:ℝ)) w).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- True pointwise test bounds, with no normal source field. -/
theorem cylinderTest_bounds (L R:ℝ) (w:ℂ):
    0≤cylinderTest L R w ∧ cylinderTest L R w≤1:=by
  by_cases hw:0<w.im
  · rw [cylinderTest,waistCutoff,ite_eq_left hw]
    have hp:=periodWeight_bounds L (waistTime w)
    have hk:=radialCutoff_bounds (waistRadius w/R)
    constructor
    · exact mul_nonneg hp.1 hk.1
    · nlinarith
  · simp [cylinderTest,waistCutoff,hw]

theorem cylinderTest_diagonal_eventually_periodWeight (L:ℝ) (w:ℂ) (hw:0<w.im):
    ∀ᶠn:ℕ in atTop,cylinderTest L (n+1:ℝ) w=periodWeight L (waistTime w):=by
  filter_upwards [radialCutoff_scaled_eventually_one (waistRadius w)] with n hn
  simp only [cylinderTest,waistCutoff,ite_eq_left hw,hn,mul_one]

end WP.V5.Stage1.CylinderCompact
