import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartQuotient

/-! Change of coefficients on the original normalized projective charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : R)

private theorem equation_map_coefficients :
    MvPolynomial.map f (equation R A B) = equation S (f A) (f B) := by
  simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]

/-- The change of coefficients preserves both relations in the original affine chart. -/
def normalizedChartCoefficientMap (j : Fin 3) :
    normalizedChartRing R A B j →+* normalizedChartRing S (f A) (f B) j := by
  let m := Ideal.Quotient.mk (normalizedChartIdeal S (f A) (f B) j)
  let g := m.comp (MvPolynomial.map f)
  have h : normalizedChartIdeal R A B j ≤ RingHom.ker g := by
    rw [normalizedChartIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change m (MvPolynomial.map f (X j - 1)) = 0
      rw [map_sub, MvPolynomial.map_X, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (s := Set.range (normalizedChartRelations S (f A) (f B) j))
          (Set.mem_range_self (0 : Fin 2)))
    · change m (MvPolynomial.map f (equation R A B)) = 0
      rw [equation_map_coefficients]
      exact normalizedChart_equation S (f A) (f B) j
  exact Ideal.Quotient.lift _ g fun _ hx => h hx

theorem normalizedChartCoefficientMap_variable (j i : Fin 3) :
    normalizedChartCoefficientMap f A B j (normalizedChartVariable R A B j i) =
      normalizedChartVariable S (f A) (f B) j i := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (X i)) = _
  rw [MvPolynomial.map_X]
  rfl

theorem normalizedChartCoefficientMap_ground (j : Fin 3) (r : R) :
    normalizedChartCoefficientMap f A B j (algebraMap R (normalizedChartRing R A B j) r) =
      algebraMap S (normalizedChartRing S (f A) (f B) j) (f r) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (C r)) = _
  rw [MvPolynomial.map_C]
  rfl

/-- Changing coefficients commutes with the original infinity section in its chart. -/
theorem normalizedMarkedEvaluation_comp_coefficientMap :
    (normalizedMarkedEvaluation S (f A) (f B)).comp (normalizedChartCoefficientMap f A B 1) =
      f.comp (normalizedMarkedEvaluation R A B) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change normalizedMarkedEvaluation S (f A) (f B)
      (normalizedChartCoefficientMap f A B 1 (algebraMap R (normalizedChartRing R A B 1) r)) =
      f (normalizedMarkedEvaluation R A B (algebraMap R (normalizedChartRing R A B 1) r))
    rw [normalizedChartCoefficientMap_ground, normalizedMarkedEvaluation_ground,
      normalizedMarkedEvaluation_ground]
  · intro i
    change normalizedMarkedEvaluation S (f A) (f B)
      (normalizedChartCoefficientMap f A B 1 (normalizedChartVariable R A B 1 i)) =
      f (normalizedMarkedEvaluation R A B (normalizedChartVariable R A B 1 i))
    rw [normalizedChartCoefficientMap_variable, normalizedMarkedEvaluation_variable,
      normalizedMarkedEvaluation_variable]
    fin_cases i <;> simp

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
