import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneObstructionVanishing

/-! Global generation and split moving cuts in low logarithmic powers.
All assertions use the original stable marked geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)

attribute [local instance] Divisor.finite Divisor.reduced Divisor.closed Divisor.lft

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable [IsAlgClosed K]

variable [CharZero K]

theorem power_generated (hr : 2 < 2 * g + n) (he : 2 ≤ e) : Generated F e := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  exact generated F (fun p hp => point_vanishing F p hp hr (by omega))

theorem good_cut (hr : 2 < 2 * g + n) (he : 2 ≤ e) (S : Set X) (hS : S.Finite) :
    ∃ D : Divisor F e, Good D.toCut ∧ Disjoint S (Set.range D.f) := by
  obtain ⟨D,hD⟩ := move F hr (by omega) (power_generated F hr he) S hS
  exact ⟨D,D.good hr (by omega),hD⟩

theorem split_symbol (hr : 2 < 2 * g + n)
    (x : Triple F) (S : Set X) (hS : S.Finite) :
    ∃ (C : Divisor F 3) (D : Divisor F 2) (p : Data x C.count D.count),
      p.cubic = C.toCut ∧ p.quad = D.toCut ∧ Good p.cubic ∧ Good p.quad ∧
      Apart p.cubic p.quad ∧ Disjoint S (Set.range C.f ∪ Set.range D.f) :=
  geometric_symbol F hr (power_generated F hr (by decide)) (power_generated F hr (by decide))
    x S hS

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
