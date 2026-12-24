import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroTurn

/-! Variable widths in the literal WP integral for a single peripheral pair threshold. -/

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

open Physical Physical.Boundary OpenSmoothChartArrows MeasureTheory WP.External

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

set_option maxHeartbeats 1300000 in
-- Use exactly the cover whose normalized weights appear in the cohomology pairing.
theorem source_turn :
    ∃ (σ : PositiveInternalCuffLengths g (n + 1) → MarkedClass (P₁) 0)
      (hσ : WaistSection (D₁) σ) (J : Identification g (C₁)) (N : Scalar hr₁ 0)
      (O : OrbifoldMeasureCharts (P₁) (sectionFN (F₁) hσ) (M₁) (C₁) (ν₁)),
      CuffSites (hr := hr₁) (sectionFN (F₁) hσ) (C₁) J (N.metrics.curvature 0) ∧
      PairReads hr₁ J ∧
      (∀ i, Measurable (J.point hr₁ (sectionFN (F₁) hσ) O i)) ∧
      ∀ (p q : Fin (n + 1)) (a : ℝ), 0 < a →
      ∀ (θ : Index (families hr₁) → RealModel d₀ → Alt d₀ 1)
        (T : Index (families hr₁) → RealModel d₀ → Alt d₀ 2),
      (∀ b, ∀ x ∈ smoothPart hr₁ ((fullCover hr).piece b),
        BandActive a (pairMoment p q ∘ J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
          (θ ((V₀).piece b).target) (T ((V₀).piece b).target) x) →
      (∀ b, ∀ᵐ x, x ∈ smoothPart hr₁ ((fullCover hr).piece b) →
        Turns a (pairMoment p q ∘ J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
          (θ ((V₀).piece b).target) (T ((V₀).piece b).target)
          (N.metrics.curvature 0 ((V₀).piece b).target x) x) →
      ∃ δ, Shrinks (hr := hr₁) a δ ∧
      Tendsto (fun j => ∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          turn a (pairMoment p q ∘ J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
            (δ ((V₀).piece b).target j) (θ ((V₀).piece b).target) (T ((V₀).piece b).target) x))
        atTop (𝓝 ((ν₁) {x | a ≤ pairMoment p q x}).toReal) := by
  have hd : 0 < d₀ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨σ, hσ, J, N, O, hJ, hR, hm, ht⟩ := zero_turn hr₁ hd
  refine ⟨σ, hσ, J, N, O, hJ, hR, hm, fun p q a ha θ T hθ hv => ?_⟩
  obtain ⟨δ, hδ, hl⟩ := ht _ (fullCover hr) (pairMoment p q) (measurable_pairMoment _ _)
    a ha θ T hθ hv
  refine ⟨δ, hδ, hl.congr' (Eventually.of_forall fun j => ?_)⟩
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
  filter_upwards with x
  rw [full_weight hr]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
