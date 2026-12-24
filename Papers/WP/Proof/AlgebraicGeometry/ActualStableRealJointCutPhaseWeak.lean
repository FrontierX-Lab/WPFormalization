import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseSource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSmul

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}

variable {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}

open Weak

theorem angular_weak (hm : Represented m x) (ha : Active h p q (m x)) :
    Differentials (T.angular m) (T.horizontalForm m) x := by
  obtain ⟨S,hS⟩ := T.local_sum hm.continuous ha
  have hw (i : I) : Differentials (fun y => T.arm m y i) (fun y => T.bend m y i) x :=
    Differentials.smul_df (T.rho_regular i hm ha) (T.regular i m x hm ha).2
  have hh := Differentials.sum (s := S) (f := fun i y => T.arm m y i)
    (g := fun i y => T.bend m y i) (fun i _ => hw i)
  refine hh.congr ?_ ?_
  · filter_upwards [hS] with y hy
    rw [Finset.sum_apply]
    exact T.angular_sum hy
  · filter_upwards [hS] with y hy
    rw [Finset.sum_apply]
    exact T.horizontal_sum hy

theorem forms_weak (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    (ha : Active h p q (m x)) :
    Differentials (fun y => (T.forms s y).1) (fun y => (T.forms s y).2) x := by
  have hu := T.forms_near hs hp hm ha he
  refine (T.angular_weak hm ha).congr ?_ ?_
  · filter_upwards [hu] with y hy using congrArg Prod.fst hy
  · filter_upwards [hu] with y hy using congrArg Prod.snd hy

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
