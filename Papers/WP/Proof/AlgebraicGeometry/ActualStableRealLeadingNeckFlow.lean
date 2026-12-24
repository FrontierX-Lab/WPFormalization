import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckTranslation

/-! A zero-twist restricted action determines its exact form on every real neck fibre. -/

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

theorem lengths_fixed (u : H) (y : S.X) : (A.read (u • y)).1 = (A.read y).1 := by
  apply V.embedded.injective
  have hh := readWords_move (S := S) y u.val⁻¹ w
  rw [inv_inv,MulAction.mem_stabilizer_iff.mp ((H).inv_mem u.property)] at hh
  rw [A.words,A.words,← hh]
  rfl

variable {m : ℕ} {Z : Fin m → Fixed} (x : PositiveLengths r) (B : Parts A.D Z)

theorem turn_sewn (j : Fin r) (t : ℝ) (s : Fin r → ℝ) (y : labels Z) :
    A.sewn x B (s + Pi.single j t,y) = A.turn j t (A.sewn x B (s,y)) := by
  rw [A.eq_sewn,A.read_turn,A.read_sewn]
  rfl

theorem turn_sum (ha : A.Covariant) (u : H) (t : Fin r → ℝ) (y : labels Z)
    (I : Finset (Fin r)) :
    A.read (u • A.sewn x B (∑ j ∈ I, Pi.single j (t j),y)) =
      shift (∑ j ∈ I, Pi.single j (t j)) (A.read (u • A.sewn x B (0,y))) := by
  induction I using Finset.induction_on with
  | empty => simp [shift]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,add_comm,A.turn_sewn,A.turn_move ha,A.read_turn,ih]
    simp only [shift,add_assoc]

theorem all_turns (ha : A.Covariant) (u : H) (t : Fin r → ℝ) (y : labels Z) :
    A.read (u • A.sewn x B (t,y)) =
      (x,(A.read (u • A.sewn x B (0,y))).2.1 + t,(A.read (u • A.sewn x B (0,y))).2.2) := by
  have hh : (∑ j, Pi.single j (t j) : Fin r → ℝ) = t := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := A.turn_sum x B ha u t y Finset.univ
  rw [hh] at h
  rw [h,shift,A.lengths_fixed,A.read_sewn]

end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
