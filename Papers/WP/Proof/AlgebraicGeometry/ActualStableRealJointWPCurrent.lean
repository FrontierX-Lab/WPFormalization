import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPWeakLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonHeight

/-! Compact cohomology classes realized by currents of degree two.
The tests use only the given form and smooth representatives on the full atlas. -/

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


/-- One sequence works for all tests in any finite collection of chart domains.
Agreement on compact subsets of the interior is eventual, including germs. -/
def RepresentsCurrent (c : DegreeTwo hr) (α : Idx → V → Alt d₀ 2) : Prop :=
  ∀ {I : Type} [Finite I] (a : I → Idx) (K : I → Set V),
    (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (charts hr).C.chart (a i)) →
    ∃ u : ℕ → FormTwo hr, (∀ j, cuspClass hr (u j) = c) ∧
      (∀ i, ∀ S : Set V, IsCompact S → S ⊆ smoothOpen hr i →
        ∀ᶠ j in atTop, ∀ x ∈ S, (u j).val.val i =ᶠ[𝓝 x] α i) ∧
      ∀ i, ∀ {k} (e : k + 2 = 2 * d₀) (τ : V → Alt d₀ k), ContinuousOn τ (K i) →
        let f (x : V) := TestDensity.value e (τ x) (α (a i) x)
        IntegrableOn f (K i) ∧
        Tendsto (fun j => ∫ x in K i, TestDensity.value e (τ x) ((u j).val.val (a i) x))
          atTop (𝓝 (∫ x in K i, f x))

namespace SmoothCurves.Metrics
variable {hr} (M : Metrics hr)

/-- No residue term on the nodal locus is lost by replacing the metric by smooth cutoffs. -/
theorem represents_current
    (hm : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → M.Moderate 0 i p) :
    RepresentsCurrent hr ((2 * Real.pi ^ 2) • StableReal.Joint.logarithmic hr)
      (fun i => extDeriv ((M.connections.potential 0).form i)) := by
  intro I _ a K hk hi
  obtain ⟨H, hH⟩ := M.common_height hm a K hk hi
  let U := M.connections.potential 0
  exact ⟨U.compactForm H, U.compact_class H,
    fun i S hS h => U.compact_agrees H i hS h,
    fun i _ e τ hτ => M.weak_limit H (a i) e (hk i) (hi i) (hH i) τ hτ⟩

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
