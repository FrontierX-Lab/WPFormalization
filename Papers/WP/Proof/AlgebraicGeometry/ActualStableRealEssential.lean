import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionIrreducible

/-! Isolate unmarked curves and reducible curves with no removable marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology

open SepTree.Attach

/-- Every proper selection of marks in the stable range loses stability. -/
def essential {L : Type} [Field L] (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n) :
    Prop :=
  ∀ {m : ℕ}, m < n → 2 < 2 * g + m → ∀ i : Fin m ↪ Fin n,
    ¬ HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F)

/-- The unmarked and essential reducible cases suffice for the full valuative criterion. -/
theorem reduce_essential
    (h₀ : ∀ {g : ℕ}, 2 ≤ g → ∀ (V L : Type) [CommRing V] [IsDomain V] [ValuationRing V]
      [Algebra ℂ V] [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
      (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g 0),
      ¬ Splits F → ModelExists V F)
    (h : ∀ {g n : ℕ}, 0 < g → 2 ≤ n →
      ∀ (V L : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
        [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
        (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n),
        ¬ Splits F → ¬ IrreducibleSpace ↥F.prestable.curve → essential F → ModelExists V F)
    (hr : 2 < 2 * g + n) : Valuative g n := by
  induction ed : WP.dimension g n using Nat.strong_induction_on generalizing g n with
  | h d ih =>
    by_cases hg : g = 0
    · subst g
      exact rational_valuative n
    by_cases hn : n = 1
    · subst n
      by_cases he : g = 1
      · subst g
        exact elliptic_valuative
      exact one_mark_valuative (by omega) (ih (WP.dimension g 0)
        (by unfold WP.dimension at *; omega) (by omega) rfl)
    intro V L _ _ _ _ _ _ _ _ F
    by_cases hs : Splits F
    · apply split_step F hs
      intro a b hab hlt A
      exact ih _ (hlt.trans_eq ed) hab rfl V L A
    by_cases hn₀ : n = 0
    · subst n
      exact h₀ (by omega) V L F hs
    by_cases hess : essential F
    · apply h (by omega) (by omega) V L F hs _ hess
      intro hI
      let i : Fin 1 ↪ Fin n := Fin.castLEEmb (by omega)
      exact hess (by omega) (by omega) i (actualSelectedOneStable
        (Spec.algebraMap V L ≫ Spec.algebraMap ℂ V) i F (by omega) (geometrically_irreducible F))
    unfold essential at hess
    push Not at hess
    obtain ⟨m, hm, hm', i, hi⟩ := hess
    exact OpenExpansion.extend_selection hm' F i hi
      (ih (WP.dimension g m) (by unfold WP.dimension at *; omega) hm' rfl V L
        (actualStableSelectedMarks i F hi))

end WP.AlgebraicGeometry.MarkedCurves.StableReal
