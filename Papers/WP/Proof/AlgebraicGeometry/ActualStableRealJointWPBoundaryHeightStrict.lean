import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryQuadratic

/-! Add a negative quadratic potential to dominate the smooth background terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

end Poincare

namespace Boundary

open Pieces Pieces.Moving.FibreIntegral Poincare
local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)

variable {m : ℕ} (W : (domains hr).FiniteCover m)

theorem height_potential_strict :
    ∃ H : Height hr, ∀ i, ∀ p ∈ (W.piece i).realSupport,
      ∃ (s : V → ℝ) (K : ℝ), 0 ≤ K ∧ ∀ᶠ x in 𝓝 p,
        x ∈ smoothOpen hr (W.piece i).target →
        ‖s x‖ ≤ K ∧ ContDiffAt ℝ ∞ s x ∧ ∀ u,
          dir u (dir u s) x + dir (J₀ u) (dir (J₀ u) s) x ≤
            -(dir u (H.value (W.piece i).target) x)^2 - ‖u‖^2 := by
  obtain ⟨H,hH⟩ := height_potential hr W
  refine ⟨H,fun i p hp => ?_⟩
  obtain ⟨s,K,hK,h⟩ := hH i p hp
  have hb := penalty_smooth.continuous.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖penalty p‖))
  refine ⟨s + penalty, K + (‖penalty p‖ + 1), by positivity, ?_⟩
  filter_upwards [h.eventually_nhds,hb] with x hx hb' hu
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y := by
    filter_upwards [hx,(smooth_open hr _).eventually_mem hu] with y hy hy' using (hy hy').2.1
  obtain ⟨h₁,h₂,h₃⟩ := hx.self_of_nhds hu
  refine ⟨(norm_add_le _ _).trans (add_le_add h₁ (le_of_lt hb')),
    h₂.add penalty_smooth.contDiffAt,fun u => ?_⟩
  rw [second_penalty hs,second_penalty hs,add_add_add_comm,sub_eq_add_neg]
  exact add_le_add (h₃ u) (penalty_trace x u)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
