import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNOriginChange

/-! Patch local centers over positive length space to a single physical FN chart. -/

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

def Local (S : Test) : Prop :=
  ∀ l : L₀, ∃ (U : Set L₀) (o : L₀ → L₀), IsOpen U ∧ l ∈ U ∧
    (∀ z ∈ U, ContinuousAt o z) ∧ ∀ u x, (u,x) ∈ S → logs D (u x) ∈ U →
      ContDiffAt ℝ 1 (fun z => raw F (u z) - o (logs D (u z))) x

def SmoothLengths (D : ReferencePants G P g) (S : Test) : Prop :=
  ∀ u x, (u,x) ∈ S → ∀ i, ContDiffAt ℝ 1 (cuff D i ∘ u) x


theorem global (S : Test) (h : Local F S) (hs : SmoothLengths D S) :
    ∃ B : BorderedWP.ClassicalFNCoordinates D L,
      ∀ u x, (u,x) ∈ S → ContDiffAt ℝ 1 (coords B ∘ u) x := by
  choose U o hU hmem hc ht using h
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, L₀)
    isClosed_univ U hU (fun l _ => mem_iUnion.mpr ⟨l,hmem l⟩)
  have ha : Continuous (average ρ o) := average_continuous ρ o
    fun i x hx => hc i x (hρ i hx)
  refine ⟨F.withContinuousTwistOrigin (internal (average ρ o)) (internal_continuous ha),?_⟩
  intro u x hx
  apply regular F _ ha u x (hs u x hx)
  exact average_regular ρ o (logs D ∘ u) (raw F ∘ u) x
    (logs_regular F _ _ (hs u x hx)) fun i hi => ht i u x hx (hρ i hi)

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
