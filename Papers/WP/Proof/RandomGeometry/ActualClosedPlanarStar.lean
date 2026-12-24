import Papers.WP.Proof.RandomGeometry.ClosedPlanarStar
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Ordered star contributions on the actual WP family at all cusp densities. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.RandomGeometry Filter
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "P₀" =>
  actualPsiTheory (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
local notation "I₀" => (G₀).toIntersectionRealization
local notation "T₀" =>
  actualCanonicalWPMulticurveTopology I₀ actual_joint_cohomological_comparison

set_option maxHeartbeats 1200000 in
-- The common geometry fixes all dependent moduli and primitive class indices.
/-- The relative identity holds before any limiting density is selected.
The second conclusion allows both zero and infinite limiting density. -/
theorem actual_closed_star_moment (r : ℕ) (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hab : ∀ i, lo i ≤ hi i) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ g in atTop,
      closedStarMean T₀ g (n g) r k lo hi =
        e g * generalPlanarStarWeight P₀ r k lo hi (primitiveSaddleX g (n g))) ∧
    ∀ l : ℝ≥0∞, Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ) / g)) atTop (𝓝 l) →
      Tendsto (fun g => closedStarMean T₀ g (n g) r k lo hi) atTop
        (𝓝 (generalPlanarStarWeight P₀ r k lo hi (planarDensitySaddle l))) := by
  have h := actual_joint_wp_cut_source.2.2.2.2
  obtain ⟨e, he, hh⟩ := closed_star_relative T₀ h.1 h.2.1 r k hk n hn lo hi hlo hab
  refine ⟨⟨e, he, hh⟩, ?_⟩
  intro l hl
  have hw := ((general_planar_star_weight_continuous P₀ r k lo hi).tendsto _).comp
    (primitive_saddle_tendsto_density_fast n hn l hl)
  have hprod := he.mul hw
  rw [one_mul] at hprod
  exact hprod.congr' (hh.mono fun _ h => h.symm)

end WP.V5.GenuineChildCut
