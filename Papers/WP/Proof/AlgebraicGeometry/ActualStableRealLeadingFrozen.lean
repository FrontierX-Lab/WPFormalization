import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLengthCancel

/-! Freeze the neck lengths when evaluating any measurable change of twist origin. -/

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



namespace Offsets

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E} (G : Offsets S)
variable (A : Adapted S V w pr)
local notation "J" => cutFNPositiveCoordinates A.D A.slot
local notation "X" => PositiveLengths r × Raw A.D

def inverse : Offsets S where
  origin x i := -G.sign i * G.origin x i
  measurable := measurable_pi_iff.mpr fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp G.measurable)
  sign := G.sign
  signed := G.signed

theorem apply_inverse (p : PositiveFNDomain S.g S.n) : G.apply (G.inverse.apply p) = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  rcases G.signed i with h|h <;> simp [apply,inverse,h]

def frozen (x : PositiveLengths r) : Offsets S where
  origin L := G.origin fun i => Sum.elim x.val (fun _ => L i) (A.slot i)
  measurable := G.measurable.comp (measurable_pi_iff.mpr fun i => by
    cases A.slot i with
    | inl j => exact measurable_const
    | inr j => exact measurable_pi_apply i)
  sign := G.sign
  signed := G.signed

def change (v : X) : X := J (G.apply ((J).symm v))

def onSlice (x : PositiveLengths r) (u : Raw A.D) : Raw A.D := (G.change A (x,u)).2

theorem change_eq (x : PositiveLengths r) (u : Raw A.D) :
    G.change A (x,u) = (x,G.onSlice A x u) := by
  refine Prod.ext ?_ rfl
  change (J ((J).symm (x,u))).1 = x
  rw [MeasurableEquiv.apply_symm_apply]

theorem inverse_slice (x : PositiveLengths r) (u : Raw A.D) :
    G.onSlice A x (G.inverse.onSlice A x u) = u := by
  have hh : G.change A (G.inverse.change A (x,u)) = (x,u) := by
    simp only [change,MeasurableEquiv.symm_apply_apply,G.apply_inverse,
      MeasurableEquiv.apply_symm_apply]
  rw [G.inverse.change_eq,G.change_eq] at hh
  exact (Prod.mk.inj hh).2

end Offsets

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
