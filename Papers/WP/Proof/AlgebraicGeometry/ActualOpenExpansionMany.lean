import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionPrepare
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedResolveCollision

/-! Extend an arbitrary ordered set of additional marks over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {g n : ℕ}

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

open StableMarkedFamilyOver StableReal SepTree.Attach


variable [Algebra ℂ V] [IsAlgClosed L]

/-- The new section may specialize to a node or to any existing marking. -/
theorem extend_last (hr : 2 < 2 * g + n) (G : StableMarkedCurveFamily k g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (h : ModelExists V (actualStableSelectedMarks Fin.castSuccEmb G hG)) :
    ModelExists V G := by
  rcases from_model hr G hG h with H | ⟨E, z, a, i, ha, hz, hi⟩
  · exact H
  obtain ⟨D, f, hf, hold, hnew, hiso⟩ :=
    SepTree.resolve_collision E i a ha (distinct G hG E z a i hz) hi
  exact ⟨D, apply_modification G hG E z D f hf hold (by rw [hnew, hz]) hiso⟩

/-- The stable extension problem for any selection retaining stability on the
generic fibre implies the one for all the original markings, in their original order. -/
theorem extend_selection {m : ℕ} (hr : 2 < 2 * g + m)
    (F : StableMarkedCurveFamily k g n)
    (i : Fin m ↪ Fin n)
    (hi : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F))
    (hiV : ModelExists V (actualStableSelectedMarks i F hi)) :
    ModelExists V F := by
  induction n with
  | zero =>
    have hm : m = 0 := by simpa using Fintype.card_le_of_injective _ i.injective
    subst m
    exact all_selected F i hi hiV
  | succ n ih =>
    have hm : m ≤ n + 1 := by simpa using Fintype.card_le_of_injective _ i.injective
    rcases hm.eq_or_lt with rfl | hlt
    · exact all_selected F i hi hiV
    obtain ⟨σ, hs, h₀, hv⟩ := prepare (Nat.le_of_lt_succ hlt) F i hi hiV
    exact undo_permutation F σ (extend_last (by omega) _ hs (ih _ _ h₀ hv))

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
