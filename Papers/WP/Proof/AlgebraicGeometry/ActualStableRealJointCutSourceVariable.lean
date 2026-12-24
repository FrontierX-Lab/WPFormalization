import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroVariable

/-! Variable widths in the literal WP integral for simultaneous peripheral pair thresholds. -/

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

set_option maxHeartbeats 1300000 in
-- Use exactly the cover whose normalized weights appear in the cohomology pairing.
theorem source_variable :
    ∃ (σ : PositiveInternalCuffLengths g (n + 1) → MarkedClass (P₁) 0)
      (hσ : WaistSection (D₁) σ) (J : Identification g (C₁)) (N : Scalar hr₁ 0)
      (O : OrbifoldMeasureCharts (P₁) (sectionFN (F₁) hσ) (M₁) (C₁) (ν₁)),
      CuffSites (hr := hr₁) (sectionFN (F₁) hσ) (C₁) J (N.metrics.curvature 0) ∧
      PairReads hr₁ J ∧
      (∀ i, Measurable (J.point hr₁ (sectionFN (F₁) hσ) O i)) ∧
      ∀ (κ : Type) [Fintype κ] (p q : κ → Fin (n + 1)) (a : κ → ℝ), (∀ i, 0 < a i) →
      ∀ (δ : Index (families hr₁) → ℕ → RealModel d₀ → κ → ℝ)
        (T : Index (families hr₁) → RealModel d₀ → κ → Alt d₀ 2),
      (∀ b, Boundary.AdmissibleWidths ((fullCover hr).normalized (comparisons hr₁) b) a
        (fun k => pairMoment (p k) (q k) ∘
          J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
        (δ ((V₀).piece b).target) (T ((V₀).piece b).target)) →
      Tendsto (fun j => ∑ b, ∫ x,
        varied a (fun k => pairMoment (p k) (q k) ∘
          J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
          (δ ((V₀).piece b).target j) ((V₀).normalized S₀ b).realWeight
          (N.metrics.curvature 0 ((V₀).piece b).target) (T ((V₀).piece b).target) x)
        atTop (𝓝 ((ν₁) (retained a (fun k => pairMoment (p k) (q k)))).toReal) := by
  have hd : 0 < d₀ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨σ, hσ, J, N, O, hJ, hR, hm, ht⟩ := zero_variable hr₁ hd
  refine ⟨σ, hσ, J, N, O, hJ, hR, hm, fun κ _ p q a ha δ T hT => ?_⟩
  have hl := ht _ (fullCover hr) κ (fun k => pairMoment (p k) (q k))
    (fun k => measurable_pairMoment _ _) a ha δ T hT
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
  filter_upwards with x
  unfold varied
  rw [full_weight hr]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
