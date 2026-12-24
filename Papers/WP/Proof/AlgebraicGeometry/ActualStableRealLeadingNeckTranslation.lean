import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckTwist

/-! Track neck translations through an arbitrary measured adapted chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}


namespace Adapted

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}
local notation "H" => MulAction.stabilizer S.G w
variable (A : Adapted S V w pr)

def shift {D : MulticurveCutData n r} (t : Fin r → ℝ) (p : PositiveLengths r × Raw D) :
    PositiveLengths r × Raw D := (p.1,p.2.1 + t,p.2.2)

def index (j : Fin r) := A.slot.symm (.inl j)

def Covariant : Prop := ∀ (u : H) j y t,
  A.base (u • A.base.symm (borderedFNTwistCoordinate (A.index j) (A.base y) t)) =
    borderedFNTwistCoordinate (A.index j) (A.base (u • y)) t

theorem at_index (p : PositiveFNDomain S.g S.n) (j : Fin r) (t : ℝ) :
    cutFNPositiveCoordinates A.D A.slot (borderedFNTwistCoordinate (A.index j) p t) =
      shift (Pi.single j t) (cutFNPositiveCoordinates A.D A.slot p) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (funext fun c => ?_))
  · change p.val.2 (A.index k) + (if A.index k = A.index j then t else 0) =
      p.val.2 (A.index k) + (Pi.single j t : Fin r → ℝ) k
    simp [index,Pi.single_apply]
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  simp [cutFNPositiveCoordinates,shift,borderedFNTwistCoordinate,index]

def turn (j : Fin r) (t : ℝ) (y : S.X) :=
  A.base.symm (borderedFNTwistCoordinate (A.index j) (A.base y) (A.sign (A.index j) * t))

theorem read_turn (j : Fin r) (t : ℝ) (y : S.X) :
    A.read (A.turn j t y) = shift (Pi.single j t) (A.read y) := by
  let J := cutFNPositiveCoordinates A.D A.slot
  have h := A.twists (A.base y) (A.index j) (A.sign (A.index j) * t)
  have hs : A.sign (A.index j) * (A.sign (A.index j) * t) = t := by
    rcases A.oriented (A.index j) with h|h <;> simp [h]
  simp only [comp_apply,MeasurableEquiv.symm_apply_apply,hs] at h
  have hi := A.at_index (J.symm (A.read y)) j t
  rw [show cutFNPositiveCoordinates A.D A.slot = J from rfl,J.apply_symm_apply] at hi
  exact (J.symm_apply_eq.mp h).trans hi

theorem turn_move (ha : A.Covariant) (u : H) (j : Fin r) (t : ℝ) (y : S.X) :
    u • A.turn j t y = A.turn j t (u • y) :=
  A.base.eq_symm_apply.mpr (ha u j y _)

end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
