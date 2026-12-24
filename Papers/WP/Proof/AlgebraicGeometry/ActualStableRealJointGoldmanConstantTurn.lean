import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurnCut

/-! Invariance under constant Fenchel–Nielsen rotation via varying axial normalizations. -/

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

open scoped MatrixGroups
open WP.Geometry.HyperbolicModel.Axial WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

theorem constant_turn (hu : Regular u x) (t : ℝ)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional (hu.turns F j (t := fun _ => t) contDiffAt_const) R hp w v =
      surfaceFunctional hu R hp w v := by
  obtain ⟨A,hA,ha⟩ := hu.axis F j
  have hc {p : V → Raw} (h : Regular p x) :
      surfaceFunctional (h.conjugated_regular hA) R hp w v = surfaceFunctional h R hp w v := by
    apply surface_lines F h _ R hp v w <;>
      exact Eventually.of_forall fun _ => (toMarkedClass_markedFrickeConjugate _ _).symm
  have ht := hu.turns F j (t := fun _ => t) contDiffAt_const
  rw [← hc ht, ← hc hu]
  let k := proj (diagonal t)
  have hk (z : V) : physicalAxisTranslation (A z) t = proj (A z) * k * (proj (A z))⁻¹ := by
    change proj _ = _
    rw [map_mul, map_mul, map_inv]
  apply framed_turn _ _ k R hp
  · intro a hb
    apply ha.mono
    intro z hz
    have hl := (turn_sides F (u z) j t _ hz).2.1 ⟨a,hb⟩
    simp only [conjugated_hom, hl, one_mul, inv_one, mul_one]
  · intro a hb
    apply ha.mono
    intro z hz
    have hr := (turn_sides F (u z) j t _ hz).2.2 ⟨a,hb⟩
    simp only [conjugated_hom, hr, hk]
    group
  · intro S
    apply ha.mono
    intro z hz
    have hs := (turn_hnn F (u z) j t _ hz S).2.2
    simp only [conjugated_hom, hs, hk]
    group

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
