import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMarkedSections

/-! Smoothness and the Levi identity only involve the physical twist and length data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

theorem by_potentials (J : Identification g C) (N : Scalar hr L) (S : Test)
    (h : Lifts hr D J N S) (hp : ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x)
    (hrd : Readout F S) (hs : SmoothLengths D S) :
    ∃ B : BorderedWP.ClassicalFNCoordinates D L, J.ByPotentials hr B N := by
  obtain ⟨B,hB⟩ := global_of_sections F S hrd hs (marked_section hr F J N S h hp hrd hs)
  refine ⟨B,fun i y hy => ?_⟩
  obtain ⟨u,hc,hu,ht⟩ := h i y hy
  refine ⟨u,hc,hu,fun b => ?_⟩
  filter_upwards [ht b] with z hz
  exact N.twist_of_hamiltonian hr B i _ z hz.2.2 (hB _ _ hz.1)

end Origin

def PathComparison (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (J : Identification g C) (N : Scalar hr L)
      (S : Set ((V → BorderedWP.MarkedClass P L) × V)),
    Origin.Lifts hr (actualWPPants g n hr) J N S ∧
    Origin.SmoothLengths (actualWPPants g n hr) S ∧ Origin.Readout F S ∧
    (∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → N.Controlled i p

theorem scalar_of_paths (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : PathComparison hr L hL) : ScalarComparison hr L := by
  obtain ⟨J,N,S,ht,hs,hrd,hp,hc⟩ := h
  obtain ⟨B,hB⟩ := Origin.by_potentials hr (actualWPStableFN g n hr L hL) J N S ht hp hrd hs
  exact ⟨B,J,N,hB,hp,hc⟩

theorem positive_paths (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → PathComparison hs L hL) :
    PositiveApproximation :=
  positive_scalar fun g n L hs hL hd => scalar_of_paths hs L hL (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
