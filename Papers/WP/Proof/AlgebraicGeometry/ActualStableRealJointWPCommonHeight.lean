import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNModerateComparison

/-! One invariant exhaustion for any finite collection of compact test domains. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace SmoothCurves.Metrics

open Poincare
variable {hr} (M : Metrics hr)

theorem common_height
    (hm : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → M.Moderate 0 i p)
    {I : Type} [Finite I] (a : I → Idx) (K : I → Set V)
    (hk : ∀ i, IsCompact (K i)) (hi : ∀ i, K i ⊆ (charts hr).C.chart (a i)) :
    ∃ H : Height hr, ∀ i, ∀ p ∈ K i, p ∉ smoothOpen hr (a i) → M.Cusp 0 H (a i) p := by
  let _ := Fintype.ofFinite I
  let _ := finiteType hr
  let _ := actual_compact hr
  let W := Pieces.compactCover (comparisons hr)
  choose T hT using fun i => Test.compact_test hr (a i) (K i) (hk i) (hi i)
  let R := Test.total hr Finset.univ T
  let Q := Test.complete hr W R
  have hQ : Test.Positive hr Q := fun i x h =>
    add_pos_of_nonneg_of_pos (R.nonnegative i x h.1) (Defining.positive hr W i h)
  let H := Test.height hr Q hQ
  refine ⟨H, fun i p hp hs => M.cusp_of_logBounds 0 H (a i) p ?_⟩
  have h₀ := hi i hp
  apply M.log_of_moderate 0 Q hQ (a i) p h₀ _ (hm _ p h₀ hs)
  apply (Test.total_lower hr Finset.univ T h₀ (Finset.mem_univ i) (hT i p hp)).trans
  filter_upwards [((charts hr).C.chartOpen _).eventually_mem h₀] with y hy
  change R.value (a i) y ≤ R.value (a i) y + Defining.value hr W (a i) y
  apply le_add_of_nonneg_right
  by_cases h : y ∈ smoothOpen hr (a i)
  · exact (Defining.positive hr W _ h).le
  rw [Defining.vanish hr W _ hy h]

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
