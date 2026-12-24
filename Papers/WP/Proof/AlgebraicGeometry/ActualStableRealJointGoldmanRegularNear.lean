import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceMoves

/-! Regularity of all holonomies persists by finite generation of the deck group. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


theorem regular_near (hu : Regular u x) : ∀ᶠ y in 𝓝 x, Regular u y := by
  have h : Group.FG (Deck G.val) := (Group.fg_iff_subgroup_fg _).mpr
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      G.val G.property.2)
  obtain ⟨S,hS⟩ := h.out
  have hn (a : Word) : ∀ᶠ y in 𝓝 x, a ∈ regularWords u y := by
    obtain ⟨A,hA,he⟩ := hu a
    have ht : ∀ᶠ y in 𝓝 x, Entries A y := by
      unfold Entries
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      exact (hA i j).eventually (by simp)
    filter_upwards [ht,he.eventually_nhds] with y hy hy' using ⟨A,hy,hy'⟩
  have hs : ∀ᶠ y in 𝓝 x, ∀ a ∈ S, a ∈ regularWords u y :=
    S.eventually_all.mpr fun a _ => hn a
  filter_upwards [hs] with y hy a
  have hh : Subgroup.closure (S : Set Word) ≤ regularWords u y :=
    (Subgroup.closure_le _).mpr hy
  rw [hS] at hh
  exact hh (Subgroup.mem_top a)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
