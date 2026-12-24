import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionMany

/-! Stable extension of irreducible curves in positive genus with arbitrary labels. -/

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

theorem positive (hg : 0 < g) (hn : 0 < n) (F : StableMarkedCurveFamily k g n)
    [IrreducibleSpace ↥F.prestable.curve] (h : Extension g 1 V L) :
    ModelExists V F := by
  let i : Fin 1 ↪ Fin n := Fin.castLEEmb hn
  have hi := actualSelectedOneStable (η ≫ Spec.algebraMap ℂ V) i F hg
    (geometrically_irreducible F)
  exact extend_selection (by omega) F i hi (h (actualStableSelectedMarks i F hi))

theorem elliptic (hn : 0 < n) (F : StableMarkedCurveFamily k 1 n)
    [IrreducibleSpace ↥F.prestable.curve] : ModelExists V F :=
  positive (by decide) hn F (elliptic_valuative V L)

theorem higher (hg : 2 ≤ g) (F : StableMarkedCurveFamily k g n)
    [IrreducibleSpace ↥F.prestable.curve] (h : Extension g 0 V L) :
    ModelExists V F := by
  cases n with
  | zero => exact h F
  | succ n => exact positive (by omega) (by omega) F (one_mark_extension (by omega) h)

theorem of_irreducible (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [IrreducibleSpace ↥F.prestable.curve] (h : 2 ≤ g → Extension g 0 V L) :
    ModelExists V F := by
  by_cases h₀ : g = 0
  · subst g; exact rational_valuative n V L F
  by_cases h₁ : g = 1
  · subst g; exact elliptic (by omega) F
  exact higher (by omega) F (h (by omega))

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
