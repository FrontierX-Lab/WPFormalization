import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZero

/-! The actual projected cusp mass in the stabilization atlas with the cap weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

theorem full_density (Ω : FormTwo hr₁) (b : Fin (finite hr).choose) (x : RealModel d₀) :
    weightedDensity hr₁ (fullCover hr) Ω b x =
      ((V₀).normalized S₀ b).realWeight x * liouville (Ω.val.val ((V₀).piece b).target x) := by
  rw [weighted_eq]
  by_cases hw : ((fullCover hr).piece b).realWeight x = 0
  · have he : ((fullCover hr).normalized (comparisons hr₁) b).realWeight x = 0 := by
      change ((fullCover hr).piece b).realWeight x / _ = 0
      rw [hw, zero_div]
    rw [← full_weight, he, zero_mul, zero_mul]
  rw [full_weight, chart_density hr₁ (fullCover hr) Ω b x hw]
  rfl

set_option maxHeartbeats 1300000 in
-- Use exactly the cover whose normalized weights appear in the cohomology pairing.
theorem source_cuts :
    ∃ (σ : PositiveInternalCuffLengths g (n + 1) → MarkedClass (P₁) 0)
      (hσ : WaistSection (D₁) σ) (J : Identification g (C₁)) (N : Scalar hr₁ 0)
      (O : OrbifoldMeasureCharts (P₁) (sectionFN (F₁) hσ) (M₁) (C₁) (ν₁)) (H : Height hr₁),
      CuffSites (hr := hr₁) (sectionFN (F₁) hσ) (C₁) J (N.metrics.curvature 0) ∧
      (∀ i, Measurable (J.point hr₁ (sectionFN (F₁) hσ) O i)) ∧
      ∀ (κ : Type) [Fintype κ] (μ : κ → BorderedWP.Moduli (P₁) 0 → ℝ) (δ : ℕ → κ → ℝ),
      (∀ i, Measurable (μ i)) → (∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ))) →
      ∀ a : κ → ℝ, Tendsto (fun j => ∑ b, ∫ z, ((V₀).normalized S₀ b).realWeight z *
        (mask a (δ j) μ (J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target z) *
          liouville ((Physical.regular hr₁ 0 ((N.metrics.gauge 0 H).truncate j)).val.val
            ((V₀).piece b).target z))) atTop (𝓝 ((ν₁) (retained a μ)).toReal) := by
  have hd : 0 < d₀ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨σ, hσ, J, N, O, hJ, hm, ht⟩ := zero_cuts hr₁ hd
  obtain ⟨H, hh⟩ := ht _ (fullCover hr)
  refine ⟨σ, hσ, J, N, O, H, hJ, hm, fun κ _ μ δ hμ hδ a => ?_⟩
  refine (hh κ μ δ hμ hδ a).congr' (Eventually.of_forall fun j => ?_)
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
  filter_upwards with z
  rw [full_density hr, mul_left_comm]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
