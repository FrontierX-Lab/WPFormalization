import Mathlib.RingTheory.LocalProperties.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartScalarAlgebra

/-! Recognizing an original monic-basis term from all its actual affine localizations. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R] [Nontrivial R] (A B : R)

/-- An element locally supported on one fixed monic-basis term has the same support
over the original ring, including when the original ring has nilpotents. -/
theorem zChartAlgebra_eq_basisTerm_of_localized
    (v : zChartAlgebra A B) (i : Fin 2) (n : ℕ)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      let f := algebraMap R (Localization.AtPrime P)
      ∃ a, zChartAlgebraScalarMap f A B v = zChartAlgebraBasisTerm (f A) (f B) i n a) :
    ∃ a, v = zChartAlgebraBasisTerm A B i n a := by
  let b := zChartAlgebra_basis A B
  let a := (b.repr v i).coeff n
  refine ⟨a, b.repr.injective ?_⟩
  ext j m
  by_cases hEqual : i = j ∧ n = m
  · obtain ⟨rfl, rfl⟩ := hEqual
    change a = ((b.repr (zChartAlgebraBasisTerm A B i n a)) i).coeff n
    rw [zChartAlgebraBasisTerm_coeff, ite_eq_left ⟨rfl, rfl⟩]
  · change (b.repr v j).coeff m = (b.repr (zChartAlgebraBasisTerm A B i n a) j).coeff m
    rw [zChartAlgebraBasisTerm_coeff, ite_eq_right hEqual]
    apply eq_zero_of_localization
    intro P hP
    let : P.IsMaximal := hP
    let f := algebraMap R (Localization.AtPrime P)
    obtain ⟨aP, haP⟩ := h P
    have hCoeff := congrArg (fun w =>
      ((zChartAlgebra_basis (f A) (f B)).repr w j).coeff m) haP
    rw [zChartAlgebraScalarMap_repr, Polynomial.coeff_map,
      zChartAlgebraBasisTerm_coeff, ite_eq_right hEqual] at hCoeff
    exact hCoeff

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
