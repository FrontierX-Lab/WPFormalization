import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActualReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracksIntegrable

/-! Retain the local domination witness together with the threshold comparison. -/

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

set_option maxHeartbeats 1200000 in
-- The two mass formulas share a dependent chart family and a regularization.
theorem reflected_tracks (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      Recharts (hr := h) (Cₙ) J (N.metrics.curvature 0) ∧
      ActualReflection h J ∧ PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m),
      (∃ H : Height h, ∀ b, UniformPerturbations N H (A.normalized (comparisons h) b)) ∧
      (∀ (μ : BorderedWP.Moduli (Pₙ) 0 → ℝ), Measurable μ → ∀ a : ℝ, 0 < a →
      ∀ (θ : Index (families h) → V → Alt d₀ 1) (T : Index (families h) → V → Alt d₀ 2),
      (∀ b, ∀ x ∈ smoothPart h (A.piece b),
        BandActive a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
          (θ (A.piece b).target) (T (A.piece b).target) x) →
      (∀ b, ∀ x ∈ smoothOpen h (A.piece b).target, liouville
        (N.metrics.curvature 0 (A.piece b).target x) ≠ 0 →
        Turns a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
          (θ (A.piece b).target) (T (A.piece b).target)
          (N.metrics.curvature 0 (A.piece b).target x) x) →
      ∃ δ, Shrinks (hr := h) a δ ∧
      (∀ j b, Integrable (fun x => (A.normalized (comparisons h) b).realWeight x *
        liouville (N.metrics.curvature 0 (A.piece b).target x +
          turn a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
            (δ (A.piece b).target j) (θ (A.piece b).target) (T (A.piece b).target) x))) ∧
      Tendsto (fun j => ∑ b, ∫ x, (A.normalized (comparisons h) b).realWeight x *
        liouville (N.metrics.curvature 0 (A.piece b).target x +
          turn a (μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
            (δ (A.piece b).target j) (θ (A.piece b).target) (T (A.piece b).target) x))
        atTop (𝓝 ((νₙ) {x | a ≤ μ x}).toReal)) := by
  obtain ⟨σ, hσ, J, N, O, hJ, hB, hα, he₀, hR, hm, hw⟩ := rechart_reflection h hd
  refine ⟨σ, hσ, J, N, O, hJ, hB, he₀, hR, hm, fun m A => ?_⟩
  obtain ⟨H, he, hh⟩ := hw m A
  refine ⟨⟨H, he⟩,fun μ hμ a ha θ T ht hv => ?_⟩
  let f := fun b => μ ∘ J.points h (sectionFN (Fₙ) hσ) O A b
  have hf (b) : Measurable (f b) := hμ.comp (hm _)
  let r : Unit → ℝ := fun _ => a
  have hr : ∀ k, 0 < r k := fun _ => ha
  have hl := tendsto_finsetSum Finset.univ fun b _ =>
    regularized_mass N H _ (he b) r hr (fun _ => f b) (fun _ => hf b)
  have hu := hh Unit (fun _ => μ) (Boundary.scale r) (fun _ => hμ) (scale_tendsto hr) r
  simp_rw [piece_density h] at hu
  simp only [retained, forall_const, r] at hl hu
  rw [← tendsto_nhds_unique hl hu]
  refine tracks_sum_integrable N H A he ha f θ T ht ?_
  intro b x hx
  exact ((frequent_regular _ _ _ _ hJ hα _ x hx.2).and_eventually
    ((smooth_open h _).eventually_mem hx.2)).mono fun y hy => hv b y hy.2 hy.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
