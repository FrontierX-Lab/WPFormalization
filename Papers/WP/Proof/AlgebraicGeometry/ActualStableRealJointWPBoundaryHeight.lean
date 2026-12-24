import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryLocalHeight

/-! The cutoff height and its controlling potentials on the finite stable atlas. -/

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

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
def Test.tripleHeight (T : Poincare.Test hr) (h : Poincare.Test.Positive hr T) : Height hr where
  value i := triple (T.value i)
  smooth i x hx := by
    have hs : ContDiffAt ℝ ∞ (slow ∘ T.value i) x :=
      ((Poincare.Test.height hr T h).smooth i).contDiffAt ((smooth_open hr i).mem_nhds hx)
    exact ((contDiffAt_const.add hs).log (slower_pos _).ne').contDiffWithinAt
  invariant a x hx _ := by rw [triple,triple,T.invariant a x hx]
  diverges i x hx hn t := by
    filter_upwards [(Poincare.Test.height hr T h).diverges i x hx hn (Real.exp t)] with z hz hs
    rw [triple,Real.le_log_iff_exp_le (slower_pos _)]
    exact (hz hs).trans (le_add_of_nonneg_left (by norm_num))

end Poincare

open Pieces Pieces.Moving.FibreIntegral

namespace Boundary

open Poincare
local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)

variable {m : ℕ} (W : (domains hr).FiniteCover m)

theorem height_potential :
    ∃ H : Height hr, ∀ i, ∀ p ∈ (W.piece i).realSupport,
      ∃ (s : V → ℝ) (K : ℝ), 0 ≤ K ∧ ∀ᶠ x in 𝓝 p,
        x ∈ smoothOpen hr (W.piece i).target →
        ‖s x‖ ≤ K ∧ ContDiffAt ℝ ∞ s x ∧ ∀ u,
          dir u (dir u s) x + dir (J₀ u) (dir (J₀ u) s) x ≤
            -(dir u (H.value (W.piece i).target) x)^2 := by
  obtain ⟨T,hT,h⟩ := Poincare.Test.exists_positive hr W
  refine ⟨Poincare.Test.tripleHeight hr T hT,fun i p hp => ?_⟩
  let j := (W.piece i).target
  have hh : p ∈ (charts hr).C.chart j := (W.piece i).inside hp
  obtain ⟨C,F,ha,he⟩ := holomorphic_adapted hr j p hh
  refine C.barrier ha he ?_ ?_ (hT j) (h i p hp)
  · filter_upwards [((charts hr).C.chartOpen j).eventually_mem hh] with y hy
    exact (T.smooth j).contDiffAt (((charts hr).C.chartOpen j).mem_nhds hy)
  filter_upwards [((charts hr).C.chartOpen j).eventually_mem hh] with y hy
  exact T.zero j y hy

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
