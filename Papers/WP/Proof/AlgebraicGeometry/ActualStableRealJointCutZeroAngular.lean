import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedMass

/-! Simultaneous curvature corrections recover the true retained cusp mass on any finite cover. -/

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

theorem piece_density {m : ℕ} (W : (domains h).FiniteCover m) (Ω : FormTwo h)
    (i : Fin m) (x : V) :
    weightedDensity h W Ω i x = (W.normalized (comparisons h) i).realWeight x *
      liouville (Ω.val.val (W.piece i).target x) := by
  rw [weighted_eq]
  by_cases hw : (W.piece i).realWeight x = 0
  · change (W.piece i).realWeight x / _ * _ = (W.piece i).realWeight x / _ * _
    rw [hw, zero_div, zero_mul, zero_mul]
  rw [chart_density h W _ _ _ hw]

set_option maxHeartbeats 900000 in
-- The two mass formulas share a dependent chart family and a regularization.
theorem zero_angular (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m), ∃ H : Height h,
      ∀ (κ : Type) [Fintype κ] (μ : κ → BorderedWP.Moduli (Pₙ) 0 → ℝ) (δ : ℕ → κ → ℝ),
      (∀ i, Measurable (μ i)) → (∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ))) →
      ∀ (a : κ → ℝ), (∀ i, 0 < a i) →
      ∀ T : Index (families h) → ℕ → V → κ → Alt d₀ 2,
      (∀ i, TransitionBound (A.normalized (comparisons h) i) a
        (fun k => μ k ∘ J.points h (sectionFN (Fₙ) hσ) O A i) (T (A.piece i).target)) →
      Tendsto (fun j => ∑ i, ∫ x,
        bent a δ (fun k => μ k ∘ J.points h (sectionFN (Fₙ) hσ) O A i)
          (fun _ => (A.normalized (comparisons h) i).realWeight)
          (fun r => (regular h 0 ((N.metrics.gauge 0 H).truncate r)).val.val (A.piece i).target)
          (T (A.piece i).target) j x)
        atTop (𝓝 ((νₙ) (retained a μ)).toReal) := by
  obtain ⟨σ, hσ, J, N, O, hJ, hR, hm, hw⟩ := zero_uniform h hd
  refine ⟨σ, hσ, J, N, O, hJ, hR, hm, fun m A => ?_⟩
  obtain ⟨H, he, ht⟩ := hw m A
  refine ⟨H, fun κ _ μ δ hμ hδ a ha T hT => ?_⟩
  have hb := tendsto_finsetSum Finset.univ fun i _ =>
    transition_mass N H _ (he i) a _ _ (fun k => (hμ k).comp (hm _)) (hT i) ha δ hδ
  rw [Finset.sum_const_zero] at hb
  have hl := hb.add (ht κ μ δ hμ hδ a)
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [piece_density h]
  exact sub_add_cancel _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
