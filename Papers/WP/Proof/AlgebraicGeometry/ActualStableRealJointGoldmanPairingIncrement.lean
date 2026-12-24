import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurnPairing

/-! Control the cross term when two velocities acquire a common direction. -/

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


local notation "Co" => (Deck G.val → Mat)

theorem pairing_increment (R : Cut D j) {ρ : Raw} {U V₀ U' V' X Y Y' T : Co}
    (hu : Cocycle ρ U) (hv : Cocycle ρ V') (hw : Cocycle ρ V₀)
    (hx : EndCondition ρ (ends R) U X)
    (hy : EndCondition ρ (ends R) V₀ Y)
    (hy' : EndCondition ρ (ends R) V' Y')
    {a b c d : ℝ} (he : U' = U + a • T) (hf : V' = V₀ + b • T)
    (ha : pairingLeft R ρ U X T = -c) (hb : pairingLeft R ρ V' Y' T = -d) :
    pairingLeft R ρ V' Y' U' = pairingLeft R ρ V₀ Y U + (c * b - d * a) := by
  have hm : pairingLeft R ρ V' Y' U = -pairingLeft R ρ U X V' :=
    relative_skew R hu hv hx hy'
  have hn : pairingLeft R ρ U X V₀ = -pairingLeft R ρ V₀ Y U :=
    relative_skew R hw hu hy hx
  rw [he, map_add, map_smul, hb, hm, hf, map_add, map_smul, ha, hn]
  simp only [smul_eq_mul]
  ring

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
