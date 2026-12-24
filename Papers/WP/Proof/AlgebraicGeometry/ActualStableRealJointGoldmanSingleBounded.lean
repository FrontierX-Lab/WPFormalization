import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundedCuff

/-! A bounded weight in one local marking represents the compact class in dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "C₁" => actualBorderedInversePrecompositionAction (P₀) 0
  (actualGeometricMarkingGroup (P₀))
local notation "F₁" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

theorem single_bounded_cuff (hd : d₀ = 1) (J : Identification g (C₁))
    {f : Idx → V → ℝ} (hf : InvariantDifference hr 0 f)
    (ha : SingleReadout (F₁) (C₁) J f)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    HasCuffClass hr (cohomologyData g n) := by
  rw [cohomologyData_stable hr]
  apply stableData_cuff_class
  obtain ⟨N, _, hp, hw⟩ := single_ratio_potentials (F₁) (C₁) hd J ha hf
  let U := N.metrics.connections.potential 0
  refine single_cuff_class hd J (fun i => extDeriv (U.form i))
    (N.metrics.represents_of_energy ?_) ?_
  · intro i p hy H he
    apply Boundary.scalar_energy N H i hy (hp i) _ he
    by_cases hs : p ∈ smoothOpen hr i
    · have hc := (N.smooth i p hs).continuousAt
      refine ⟨‖N.value i p‖ + 1, ?_⟩
      filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx _
      exact hx.le
    obtain ⟨B, hB⟩ := hb i p hy hs
    refine ⟨B, ?_⟩
    filter_upwards [hB] with x hx hu
    rw [hw i x hu]
    exact hx hu
  intro i y hy
  obtain ⟨q, hq⟩ := ha i y hy
  refine ⟨q, ?_⟩
  filter_upwards [hq, (smooth_open hr i).eventually_mem hy] with z hz hs
  exact ⟨hz.1, hz.2.1, cuff_potential (intrinsicFN (F₁)) (N := N) hs hz.2.2
    (((smooth_open hr i).eventually_mem hs).mono (hw i))⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
