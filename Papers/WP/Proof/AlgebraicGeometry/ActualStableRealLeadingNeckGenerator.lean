import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRootShore

/-! Identify primitive native twists inside the signed adapted chart. -/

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

structure Rim where
  pants : S.Decomposition
  F : BorderedWP.ClassicalFNCoordinates pants S.L
  base : A.base = F.chart.toMeasurableEquiv
  covariant : A.Covariant
  shore : ∀ j, OnShore w pants (A.index j)

theorem read_at (y : S.X) (j : Fin r) :
    (A.read y).1.val j = (A.base y).val.1 (A.index j) := by
  let J := cutFNPositiveCoordinates A.D A.slot
  have h := A.lengths (A.base y)
  rw [A.base.symm_apply_apply] at h
  change (J.symm (A.read y)).val.1 = _ at h
  have he := congrFun h (A.index j)
  change Sum.elim (A.read y).1.val _ (A.slot (A.slot.symm (.inl j))) = _ at he
  rw [Equiv.apply_symm_apply,Sum.elim_inl] at he
  exact he

namespace Rim

variable {A} (C : A.Rim)

def generators : Set (H) := {u | ∃ j m, NativePeriod C.pants (A.index j) m u.val}

def direction (A : Adapted S V w pr) (j : Fin r) : ℤ := by
  classical
  exact if A.sign (A.index j) = 1 then 1 else -1

theorem sign_direction (A : Adapted S V w pr) (j : Fin r) :
    A.sign (A.index j) = (direction A j : ℝ) := by
  rcases A.oriented (A.index j) with h|h <;> simp [direction,h]

theorem sq_direction (A : Adapted S V w pr) (j : Fin r) : direction A j * direction A j = 1 := by
  unfold direction
  split <;> norm_num

theorem read_native {u : H} {j : Fin r} {m : ℤ}
    (h : NativePeriod C.pants (A.index j) m u.val) (y : S.X) :
    A.read (u • y) = shift
      (physicalTwistPeriodVector (A.read y).1 (Pi.single j (direction A j * m))) (A.read y) := by
  let t := (direction A j * m : ℤ) • (A.read y).1.val j
  have hu : u • y = A.turn j t y := by
    apply A.base.eq_symm_apply.mpr
    have hmul : A.sign (A.index j) * t = m • (A.base y).val.1 (A.index j) := by
      simp only [t,A.read_at,zsmul_eq_mul,sign_direction,← mul_assoc,
        ← Int.cast_mul,sq_direction,one_mul]
    rw [hmul,C.base]
    exact h.acts C.F y
  have hh : physicalTwistPeriodVector (A.read y).1 (Pi.single j (direction A j * m)) =
      Pi.single j t := by
    funext k
    by_cases hk : k = j <;> simp [physicalTwistPeriodVector,hk,t,zsmul_eq_mul]
  rw [hu,A.read_turn,hh]

end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
