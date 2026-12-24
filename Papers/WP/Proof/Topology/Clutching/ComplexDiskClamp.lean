import Papers.WP.Proof.Topology.Clutching.ComplexDiskExtension

/-! The actual radial clamp from the complex plane to the original closed disk,
and the actual radial phase on the punctured plane. -/
noncomputable section
namespace WP.CircleLift
open Set Filter Topology

theorem clampScale_pos (z : ℂ) : 0 < max (1 : ℝ) ‖z‖ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

def diskClamp : C(ℂ,ClosedDisk) where
  toFun z := ⟨z / ((max (1 : ℝ) ‖z‖ : ℝ) : ℂ), by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (clampScale_pos z)]
    exact (div_le_one (clampScale_pos z)).2 (le_max_right _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.div
      (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
      (fun z => Complex.ofReal_ne_zero.mpr (clampScale_pos z).ne')

@[simp] theorem diskClamp_coe (z : ℂ) :
    (diskClamp z : ℂ) = z / ((max (1 : ℝ) ‖z‖ : ℝ) : ℂ) := rfl

theorem diskClamp_fixed (z : ClosedDisk) : diskClamp z = z := by
  apply Subtype.ext
  simp [diskClamp_coe,max_eq_left z.property]

@[simp] theorem diskClamp_boundary (z : Circle) : diskClamp z = boundaryPoint z :=
  diskClamp_fixed (boundaryPoint z)

theorem diskClamp_exterior (z : ℂ) (hz : z ≠ 0) (hn : 1 ≤ ‖z‖) :
    diskClamp z = boundaryPoint (phase z hz) := by
  apply Subtype.ext
  change z / ((max (1 : ℝ) ‖z‖ : ℝ) : ℂ) = z / (‖z‖ : ℂ)
  rw [max_eq_right hn]

/-- A total notation for phase; continuity is asserted only away from zero. -/
def planePhase (z : ℂ) : Circle := if hz : z ≠ 0 then phase z hz else 1

theorem planePhase_of_ne_zero (z : ℂ) (hz : z ≠ 0) : planePhase z = phase z hz := by
  simp only [planePhase,dite_eq_left hz]

theorem planePhase_continuousAt (z : ℂ) (hz : z ≠ 0) : ContinuousAt planePhase z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have h := continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp
    continuous_norm.continuousAt) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact congrArg (fun x : Circle => (x : ℂ)) (planePhase_of_ne_zero w hw)

end WP.CircleLift
