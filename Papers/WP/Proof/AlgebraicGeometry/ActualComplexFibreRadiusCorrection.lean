import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink

/-! A radial correction can be extended by zero from a subdisk. No
global extension of its holomorphic coordinate is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative


open MeasureTheory

namespace Density

structure Patch where
  domain : Set ℂ
  isOpen : IsOpen domain
  coord : ℂ → ℂ
  continuous : ContinuousOn coord domain
  radius : ℝ
  positive : 0 < radius
  closed : IsClosed {z | z ∈ domain ∧ ‖coord z‖ ≤ radius}

namespace Patch

variable (P : Patch) {r : ℝ}

def raw (r : ℝ) (z : ℂ) :=
  Radial.trunc r (‖P.coord z‖ ^ 2) - Radial.trunc P.radius (‖P.coord z‖ ^ 2)

open Classical in
def correction (r : ℝ) (z : ℂ) := if z ∈ P.domain then P.raw r z else 0

theorem inside (r : ℝ) {z : ℂ} (hz : z ∈ P.domain) :
    P.correction r z = P.raw r z := by
  rw [correction,ite_eq_left hz]

theorem outside (hr : 0 < r) (hle : r ≤ P.radius) {z : ℂ}
    (hz : ¬ (z ∈ P.domain ∧ ‖P.coord z‖ ≤ P.radius)) : P.correction r z = 0 := by
  by_cases hu : z ∈ P.domain
  · have hu' : P.radius < ‖P.coord z‖ := not_le.mp (fun h => hz ⟨hu,h⟩)
    have hp := P.positive
    have ha := pow_lt_pow_left₀ hu' hp.le (by decide : (2 : ℕ) ≠ 0)
    have hb := pow_le_pow_left₀ hr.le hle 2
    rw [inside P r hu, raw,Radial.trunc_log hr (by linarith [sq_nonneg r]),
      Radial.trunc_log hp (by linarith [sq_nonneg P.radius]),sub_self]
  rw [correction,ite_eq_right hu]

theorem continuous_correction (hr : 0 < r) (hle : r ≤ P.radius) :
    Continuous (P.correction r) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ P.domain
  · have hv := (P.continuous.continuousAt (P.isOpen.mem_nhds hz)).norm.pow 2
    have hc : ContinuousAt (P.raw r) z :=
      ((Radial.trunc_smooth hr).continuous.continuousAt.comp hv).sub
        ((Radial.trunc_smooth P.positive).continuous.continuousAt.comp hv)
    apply hc.congr
    filter_upwards [P.isOpen.mem_nhds hz] with w hw
    exact (P.inside r hw).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [P.closed.isOpen_compl.mem_nhds (x := z)
      (show ¬ (z ∈ P.domain ∧ ‖P.coord z‖ ≤ P.radius) from fun h => hz h.1)] with w hw
    exact (P.outside hr hle hw).symm

end Patch

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
