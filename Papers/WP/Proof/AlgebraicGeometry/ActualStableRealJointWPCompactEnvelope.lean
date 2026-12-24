import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLocalEnvelope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPInteriorCusp

/-! A compact chart domain admits one integrable bound for all complementary tests. -/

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
variable {hr} (M : Metrics hr) (H : Height hr)

variable {k : ℕ} {K : Set (RealModel (WP.dimension g n))} (i : Index (families hr))
  (e : k + 2 = 2 * WP.dimension g n)

theorem compact_envelope (hk : IsCompact K) (hi : K ⊆ (charts hr).C.chart i)
    (h : ∀ p ∈ K, p ∉ smoothOpen hr i → M.Cusp 0 H i p) {D : ℝ} (hd : 0 ≤ D) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ x ∈ K, x ∈ smoothOpen hr i →
      ∀ (j : ℕ) (τ : Alt d₀ k), ‖τ‖ ≤ D →
        ‖TestDensity.value e τ (((M.connections.potential 0).compactForm H j).val.val i x)‖ ≤
          b x := by
  classical
  have he (p : K) : M.UniformFrames H i p := by
    apply M.regular_frames H i (hi p.property)
    by_cases hp : p.val ∈ smoothOpen hr i
    · exact M.interior_cusp H i hp
    exact h p p.2 hp
  have hen (p : K) := M.local_envelope H i (he p) e hd
  let b (p : K) : V → ℝ := (hen p).choose
  have hb (p : K) := (hen p).choose_spec.1
  have hn (p : K) := (hen p).choose_spec.2.1
  have hh (p : K) := (hen p).choose_spec.2.2
  let U (p : K) := {x : V | x ∈ smoothOpen hr i → ∀ (j : ℕ) (τ : Alt d₀ k), ‖τ‖ ≤ D →
    ‖TestDensity.value e τ (((M.connections.potential 0).compactForm H j).val.val i x)‖ ≤
      b p x}
  obtain ⟨t, ht⟩ := hk.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩)
    (fun x hx => hh ⟨x, hx⟩)
  refine ⟨fun x => ∑ p ∈ t, b p x, integrable_finsetSum _ fun p _ => hb p,
    fun x => Finset.sum_nonneg fun p _ => hn p x, ?_⟩
  intro y hy hs j τ hτ
  obtain ⟨p, hp⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hp, hpy⟩ := mem_iUnion.mp hp
  exact (hpy hs j τ hτ).trans
    (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
