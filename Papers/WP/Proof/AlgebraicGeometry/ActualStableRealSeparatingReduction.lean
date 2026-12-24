import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealRationalReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOnePointExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedIndecomposable

/-! Reduce stable reduction to positive genus without a separating decomposition. -/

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

/-- It suffices to extend positive-genus curves without a decomposition at
one separating point. The single-mark case is not required at any genus. -/
theorem reduce_valuative
    (h : ∀ {g n : ℕ}, 2 < 2 * g + n → 0 < g → n ≠ 1 →
      ∀ (V L : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
        [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
        (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n),
        ¬ Splits F → ModelExists V F)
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
    · exact h hr (by omega) hn V L F hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal
