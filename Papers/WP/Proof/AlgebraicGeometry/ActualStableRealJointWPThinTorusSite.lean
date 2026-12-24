import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusSharp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutReflectedTracks

/-! Realize every measurable event on one common scalar WP chart system. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
local notation "D₀" => actualWPPants g n h
local notation "F₀" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "ν₀" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)
local notation "J₀" => Index (families h)
variable {b : ℕ} (W : (domains h).FiniteCover b)

structure Site where
  σ : PositiveInternalCuffLengths g n → MarkedClass (P₀) 0
  waist : WaistSection (D₀) σ
  J : Identification g (C₀)
  N : Scalar h 0
  O : OrbifoldMeasureCharts (P₀) (sectionFN (F₀) waist) (M₀) (C₀) (ν₀)
  H : Height h
  cuffs : CuffSites (hr := h) (sectionFN (F₀) waist) (C₀) J (N.metrics.curvature 0)
  plots : Recharts (hr := h) (C₀) J (N.metrics.curvature 0)
  positive : ∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (N.metrics.curvature 0 i x)
  reflects : ActualReflection h J
  reads : PairReads h J
  measurable : ∀ i, Measurable (J.point h (sectionFN (F₀) waist) O i)
  mass : ∀ U : Set (U₀), MeasurableSet U →
    ((ν₀) U).toReal = ∑ k, ∫ x,
      (J.points h (sectionFN (F₀) waist) O W k ⁻¹' U).indicator (fun y =>
        (W.normalized (comparisons h) k).realWeight y *
          liouville (N.metrics.curvature 0 (W.piece k).target y)) x

set_option maxHeartbeats 1200000 in
-- Match both pushforwards with the same normalized finite cover.
theorem site (hd : 0 < d₀) : Nonempty (Site h W) := by
  obtain ⟨σ,hσ,J,N,O,hJ,hB,hα,he₀,hR,hm,hw⟩ := rechart_reflection h hd
  obtain ⟨H,he,hh⟩ := hw b W
  refine ⟨⟨σ,hσ,J,N,O,H,hJ,hB,hα,he₀,hR,hm,fun U hu => ?_⟩⟩
  let μ : U₀ → ℝ := U.indicator (fun _ => 1)
  have hμ : Measurable μ := measurable_const.indicator hu
  let f := fun k => μ ∘ J.points h (sectionFN (F₀) hσ) O W k
  have hf (k) : Measurable (f k) := hμ.comp (hm _)
  let r : Unit → ℝ := fun _ => 1
  have hr : ∀ i, 0 < r i := fun _ => one_pos
  have hl := tendsto_finsetSum Finset.univ fun k _ =>
    regularized_mass N H _ (he k) r hr (fun _ => f k) (fun _ => hf k)
  have hp := hh Unit (fun _ => μ) (Boundary.scale r) (fun _ => hμ) (scale_tendsto hr) r
  simp_rw [piece_density h] at hp
  simp only [Surgery.retained,forall_const,r] at hl hp
  have h₁ : {x | 1 ≤ μ x} = U := by
    ext x
    by_cases hx : x ∈ U <;> simp [μ,hx]
  have h₂ (k) : {x | 1 ≤ f k x} = J.points h (sectionFN (F₀) hσ) O W k ⁻¹' U :=
    congrArg (fun E => J.points h (sectionFN (F₀) hσ) O W k ⁻¹' E) h₁
  rw [h₁] at hp
  simp_rw [h₂] at hl
  exact tendsto_nhds_unique hp hl

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
