import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroAngular

/-! Actual, unregularized curvature with variable-width corrections recovers the retained mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Topology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
variable {g n : ℕ} (h : 2 < 2 * g + n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery

local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "νₙ" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀

open Boundary

set_option maxHeartbeats 900000 in
-- The two mass formulas share a dependent chart family and a regularization.
theorem zero_variable (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m),
      ∀ (κ : Type) [Fintype κ] (μ : κ → BorderedWP.Moduli (Pₙ) 0 → ℝ),
      (∀ i, Measurable (μ i)) → ∀ (a : κ → ℝ), (∀ i, 0 < a i) →
      ∀ (δ : Index (families h) → ℕ → V → κ → ℝ) (T : Index (families h) → V → κ → Alt d₀ 2),
      (∀ i, AdmissibleWidths (A.normalized (comparisons h) i) a
        (fun k => μ k ∘ J.points h (sectionFN (Fₙ) hσ) O A i)
        (δ (A.piece i).target) (T (A.piece i).target)) →
      Tendsto (fun j => ∑ i, ∫ x,
        varied a (fun k => μ k ∘ J.points h (sectionFN (Fₙ) hσ) O A i)
          (δ (A.piece i).target j) (A.normalized (comparisons h) i).realWeight
          (N.metrics.curvature 0 (A.piece i).target) (T (A.piece i).target) x)
        atTop (𝓝 ((νₙ) (retained a μ)).toReal) := by
  obtain ⟨σ, hσ, J, N, O, hJ, hR, hm, hw⟩ := zero_uniform h hd
  refine ⟨σ, hσ, J, N, O, hJ, hR, hm, fun m A κ _ μ hμ a ha δ T hT => ?_⟩
  obtain ⟨H, he, ht⟩ := hw m A
  let f := fun i k => μ k ∘ J.points h (sectionFN (Fₙ) hσ) O A i
  have hf (i k) : Measurable (f i k) := (hμ k).comp (hm _)
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    regularized_mass N H _ (he i) a ha (f i) (hf i)
  have hr := ht κ μ (Boundary.scale a) hμ (scale_tendsto ha) a
  simp_rw [piece_density h] at hr
  rw [← tendsto_nhds_unique hl hr]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    original_mass N H _ (he i) a (f i) _ _ (hf i) (hT i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
