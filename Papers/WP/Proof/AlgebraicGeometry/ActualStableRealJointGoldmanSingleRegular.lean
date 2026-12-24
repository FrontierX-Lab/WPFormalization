import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTorusRegular

/-! In dimension one, smooth intrinsic Fenchel–Nielsen coordinates characterize regular lifts. -/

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

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {M₀ : WPSource.GeometricMarkingGroup (actualWPPeripheral g n hr)}
  (C₀ : BorderedWP.InversePrecompositionAction (actualWPPeripheral g n hr) L M₀)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {q : E → BorderedWP.MarkedClass (actualWPPeripheral g n hr) L}

theorem smooth_parameters {m : E → X₀} (h : ContDiffAt ℝ 1 (coords F ∘ m) p) :
    ContinuousAt m p ∧ ∀ j : Fin d₀, ContDiffAt ℝ 1 (cuff D j ∘ m) p ∧
      ContDiffAt ℝ 1 (fun z => raw F (m z) j) p := by
  have ht : ContDiffAt ℝ 1 (fun z => (F.chart (m z)).val) p := by
    obtain ⟨hl, hr'⟩ := split_projections (g := g) (n := n) ((coords F ∘ m) p)
    apply ((hl.comp p h).prodMk (hr'.comp p h)).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by simp [coords]
  have hc : ContinuousAt (F.chart ∘ m) p :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ht.continuousAt
  refine ⟨F.chart.isInducing.continuousAt_iff.mpr hc, fun j => ⟨?_, contDiffAt_pi.mp ht.snd j⟩⟩
  apply (contDiffAt_pi.mp ht.fst j).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => (chart_length F (m z) j).symm

theorem single_represented_iff (hd : d₀ = 1) :
    Represented q p ↔ ContDiffAt ℝ 1 (coords (intrinsicFN F₀) ∘ q) p := by
  refine ⟨intrinsic_regular F₀, fun h => ?_⟩
  obtain ⟨hc, ht⟩ := smooth_parameters _ h
  have hg : (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1) := by unfold WP.dimension at hd; omega
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hl, ha⟩ := ht (0 : Fin 1)
    refine ⟨_, four_regular F₀ hc hl ha, Eventually.of_forall fun z => ?_⟩
    exact ((leftProbe F₀ (0 : Fin 1)).normalized (q z)).choose_spec.1
  obtain ⟨hl, ha⟩ := ht (0 : Fin 1)
  refine ⟨_, torus_regular F₀ hc hl ha, Eventually.of_forall fun z => ?_⟩
  exact ((leftProbe F₀ (0 : Fin 1)).normalized (q z)).choose_spec.1

theorem single_coordinates (hd : d₀ = 1)
    (h : ContDiffAt ℝ 1 (coords (intrinsicFN F₀) ∘ q) p) (b : MappingClass (P₀) M₀) :
    ContDiffAt ℝ 1 (coords (intrinsicFN F₀) ∘ BorderedWP.move (P₀) L C₀ b ∘ q) p :=
  intrinsic_regular F₀ (((single_represented_iff F₀ hd).mpr h).move C₀ b)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
