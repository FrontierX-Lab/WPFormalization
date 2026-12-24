import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSplitVelocity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwistAdd

/-! Split a varying physical twist into a fixed turn and its infinitesimal twist. -/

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


theorem turn_compose (ρ : Raw) (i : Fin d₀) (s t : ℝ) :
    Holonomy.turn F ρ i (s + t) = Holonomy.turn F (Holonomy.turn F ρ i s) i t :=
  (F.physicalTwists ρ i (s + t)).unique (turn_eq F _ _ _)
    (WP.V5.BoundaryRelabelProposal.original_physicalTwistRelation_add i ρ _ _ s t
      (turn_eq F _ _ _) (turn_eq F _ _ _))

theorem turn_velocity (hu : Regular u x) {t : V → ℝ} (ht : ContDiffAt ℝ 1 t x)
    (i : Fin d₀) (v : V) :
    velocity (hu.turns F i ht) v =
      velocity (hu.turns F i (t := fun _ => t x) contDiffAt_const) v +
        (fderiv ℝ t x v) • Goldman.tangent F (Holonomy.turn F (u x) i (t x)) i := by
  let W : V × ℝ → Raw := fun a => Holonomy.turn F (u a.1) i a.2
  have hW : Regular W (x, t x) :=
    (hu.comp (a := (Prod.fst : V × ℝ → V)) (y := (x, t x)) contDiffAt_fst rfl).turns F i
      (t := Prod.snd) contDiffAt_snd
  exact split_velocity hW ht rfl (hu.turns F i ht)
    (hu.turns F i (t := fun _ => t x) contDiffAt_const)
    (turn_compose F (u x) i (t x)) (turn_regular F _ _) v

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
