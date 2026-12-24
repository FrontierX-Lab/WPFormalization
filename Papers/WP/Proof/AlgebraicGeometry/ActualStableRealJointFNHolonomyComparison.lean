import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyRegular

/-! Recover the measure comparison from locally marked algebraic families with regular PSL lifts. -/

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

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

open Origin

def germs (g : ℕ) (P : PeripheralSystem G.val n) (L : Fin n → ℝ) :
    Set ((RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L) ×
      RealModel (WP.dimension g n)) := {p | Represented p.1 p.2}

include F in
theorem lengths : SmoothLengths D (germs g P L) :=
  fun _ _ h i => Represented.cuff_regular F h i

theorem readout (hd : 0 < d₀) : Readout F (germs g P L) := by
  obtain ⟨Q⟩ := pair_nonempty F ⟨0,hd⟩
  refine Observation.readout F _ Q.read ?_ Q.separates fun _ _ h => Represented.continuous h
  intro u x hu i t
  exact (Represented.shifted F hu t).observation Q i

def ChartLaw (D : ReferencePants G P g) (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → X₀,
    (∀ᶠ z in 𝓝 y, Represented u z ∧ ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
      BorderedWP.forgetMarking P L (u z)) ∧
    ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y, N.Hamiltonian hr D i (BorderedWP.move P L C b ∘ u) z

theorem lifts (J : Identification g C) (N : Scalar hr L) (h : ChartLaw hr D J N) :
    Origin.Lifts hr D J N (germs g P L) := by
  intro i y hy
  obtain ⟨u,hu,hb⟩ := h i y hy
  refine ⟨u,hu.self_of_nhds.1.continuous,hu.mono fun _ hz => hz.2,fun b => ?_⟩
  filter_upwards [hu,hb b] with z hz hz'
  have hm := hz.1.move C b
  exact ⟨hm,hm.continuous,hz'⟩

end Holonomy

def HolonomyComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (J : Identification g C) (N : Scalar hr L),
    Holonomy.ChartLaw hr (actualWPPants g n hr) J N ∧
    (∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → N.Controlled i p

theorem paths_of_holonomy (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hd : 0 < d₀) (h : HolonomyComparison hr L) : PathComparison hr L hL := by
  obtain ⟨J,N,hc,hp,hb⟩ := h
  let F := actualWPStableFN g n hr L hL
  exact ⟨J,N,_,Holonomy.lifts hr J N hc,Holonomy.lengths F,Holonomy.readout F hd,hp,hb⟩

theorem positive_holonomy (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → HolonomyComparison hs L) :
    PositiveApproximation :=
  positive_paths fun g n L hs hL hd => paths_of_holonomy hs L hL hd (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
