import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianShift

/-! The exact affine germs of the moving finite marks and the two ends of a full turn. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open WP.Topology.PlanarJordanBridge
local notation "Strip" => Ioo (0 : ℝ) (3 / 4)
local notation "S" => (ℝ × ℝ)
variable {r t : ℝ}

variable {s : S}

theorem shift_inner (h : s.1 ∈ Strip) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ∀ᶠ w in 𝓝 z, shift s w = (2 * position s) * w := by
  have h0 : ‖radial s.1 z‖ < 3/4 := by
    rw [radial_inner _ (hz.trans (by norm_num)),norm_smul,Real.norm_of_nonneg
      (mul_pos zero_lt_two h.1).le]
    nlinarith [h.1,h.2]
  have hc : Continuous (radial s.1) := (scale h).continuous
  filter_upwards [hc.norm.continuousAt.eventually (gt_mem_nhds h0),
    continuous_norm.continuousAt.eventually (gt_mem_nhds (hz.trans_lt
      (show (1/2:ℝ) < 2/3 by norm_num)))] with w hw hk
  rw [shift,spin,taper_one hw.le, mul_one, radial_inner _ hk.le,Complex.real_smul,position]
  push_cast
  ring

theorem shift_triple (h : s.1 ∈ Strip) (i : Fin 3) :
    shift s (triple i) = ![0, position s, 2] i ∧
      ∃ c : ℂ, ∀ᶠ w in 𝓝 (triple i), shift s w = c * w := by
  have h₂ : 1 < ‖triple 2‖ := by norm_num [triple]
  fin_cases i
  · have h' := shift_inner h (z := triple 0) (by norm_num [triple])
    exact ⟨by change shift s (triple 0) = 0; rw [h'.self_of_nhds]; simp [triple],_,h'⟩
  · have h' := shift_inner h (z := triple 1) (by norm_num [triple,norm_div])
    refine ⟨?_,_,h'⟩
    change shift s (triple 1) = position s
    rw [h'.self_of_nhds]
    change 2 * position s * (1/2) = position s
    ring
  · refine ⟨shift_outer _ h₂.le,1,?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h₂)] with w hw
    exact (shift_outer s hw.le).trans (one_mul w).symm

theorem position_norm (hs : s.1 ∈ Strip) : ‖position s‖ = s.1 := by
  rw [position,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.1.le]

theorem position_start (r : ℝ) : position (r, 0) = r := by
  simp [position,circleParam]

theorem position_end (r : ℝ) : position (r, 1) = r := by
  change (r:ℂ) * (circleParam 1 : ℂ) = _
  rw [←circleParam_closes]
  exact position_start r

theorem shift_zero (r : ℝ) (z : ℂ) : shift (r, 0) z = radial r z := spin_start _

theorem shift_one (r : ℝ) (z : ℂ) :
    shift (r, 1) z = spin 1 (shift (r, 0) z) := by rw [shift_zero]; rfl

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
