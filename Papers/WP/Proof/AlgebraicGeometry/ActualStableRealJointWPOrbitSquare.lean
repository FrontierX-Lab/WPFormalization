import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSquareFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSections

/-! Projective velocity, canonical curvature square and finiteness on the actual disk system. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open MeasureTheory Relative
open scoped Real

theorem OrbitCharts.curvature (h : OrbitCharts S hx a) :
    ∃ (f : Fin S.size → Model (WP.dimension g n) × ℂ → ℝ) (A : Relative.Curvature χ₀),
      Hyperbolic A f ∧
      (∀ i z, locus χ₀ i z → Physical.Liouville.Charts (f i) (a i) (x, z)) ∧
      projectiveDensity χ₀ a = traceDensity χ₀ f := by
  obtain ⟨f, hf, ha, _⟩ := h.metric S hx
  have ht := transition_of_charts ha (h.overlap S hx)
  exact ⟨f, canonical complex_square hf.1 ht,
    canonical_hyperbolic complex_square hf.1 ht (fun i z hz => metric_of_chart (ha i z hz)),
    ha, projective_density hf.1 ha⟩

theorem OrbitCharts.square (h : OrbitCharts S hx a) :
    ∃ A : Relative.Curvature χ₀, ∀ u v,
      (∀ i, Integrable (projectiveDensity χ₀ a u v i)) ∧
      (∀ i, Integrable ((χ₀).square A u v i)) ∧
      projectiveIntegral χ₀ a u v = 2 * π ^ 2 * ∑ i, ∫ z, (χ₀).square A u v i z := by
  obtain ⟨f, A, hf, ha, he⟩ := h.curvature S hx
  refine ⟨A, fun u v => ?_⟩
  rw [he, projective_integral hf.1 ha]
  exact ⟨hf.trace_finite u v, hf.square_finite u v, hf.integrate u v (hf.square_finite u v)⟩

theorem weight_nonnegative (i : Fin S.size) (z : ℂ) :
    0 ≤ (χ₀).weight i i (x, z) := by
  rw [S.family_weight (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))]
  exact mul_nonneg (S.disk i).pad.nonneg
    (div_nonneg ((S.disk i).cutoff_nonneg _) (Finset.sum_nonneg fun l _ =>
      (S.disk l).cutoff_nonneg _))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
