import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBoundedCurrent

/-! The logarithmic class from bounded semipositive potentials in every dimension. -/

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

local notation "c₀" => complexify (WP.dimension g n)
local notation "U₀" => complexAtlas hr

theorem semipositive_current (N : Scalar hr 0)
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, Semipositive N i y)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖N.value i x‖ ≤ B) :
    RepresentsCurrent hr ((2 * Real.pi ^ 2) • StableReal.Joint.logarithmic hr)
      (fun i => extDeriv ((N.metrics.connections.potential 0).form i)) := by
  apply N.metrics.represents_of_energy
  intro i p hy H he
  apply Boundary.semipositive_energy N H i hy (hp i) _ he
  by_cases hs : p ∈ smoothOpen hr i
  · have hc := (N.smooth i p hs).continuousAt
    refine ⟨‖N.value i p‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx _
    exact hx.le
  exact hb i p hy hs

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
