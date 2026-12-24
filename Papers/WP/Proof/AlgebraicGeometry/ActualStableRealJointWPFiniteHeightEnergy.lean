import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLocalHeightEnergy

/-! One invariant exhaustion with locally finite Dirichlet energy on all test domains. -/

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

open Poincare

theorem finite_height_energy
    {I : Type} [Finite I] (a : I → Idx) (K : I → Set V)
    (hk : ∀ i, IsCompact (K i)) (hi : ∀ i, K i ⊆ (charts hr).C.chart (a i)) :
    ∃ H : Height hr, ∀ i, ∀ p ∈ K i, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn (fun x => ‖fderiv ℝ (H.value (a i)) x‖ ^ 2) (U ∩ smoothOpen hr (a i)) := by
  let _ := Fintype.ofFinite I
  let _ := finiteType hr
  let _ := actual_compact hr
  let W := Pieces.compactCover (comparisons hr)
  choose T hT using fun i => Test.compact_test hr (a i) (K i) (hk i) (hi i)
  let R := Test.total hr Finset.univ T
  let Q := Test.complete hr W R
  have hQ : Test.Positive hr Q := fun i x h =>
    add_pos_of_nonneg_of_pos (R.nonnegative i x h.1) (Defining.positive hr W i h)
  refine ⟨Test.height hr Q hQ, fun i p hp => local_height_energy hr Q hQ (a i) p (hi i hp) ?_⟩
  apply (Test.total_lower hr Finset.univ T (hi i hp) (Finset.mem_univ i) (hT i p hp)).trans
  filter_upwards [((charts hr).C.chartOpen _).eventually_mem (hi i hp)] with y hy
  change R.value (a i) y ≤ R.value (a i) y + Defining.value hr W (a i) y
  apply le_add_of_nonneg_right
  by_cases h : y ∈ smoothOpen hr (a i)
  · exact (Defining.positive hr W _ h).le
  rw [Defining.vanish hr W _ hy h]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
