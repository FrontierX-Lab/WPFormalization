import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartGenerators

/-! The genuine affine chart presentation by the cubic and a coordinate set to one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R) (j : Fin 3)

/-- The two equations defining the original normalized affine chart. -/
def normalizedChartRelations : Fin 2 → Ambient R := ![X j - 1, equation R A B]

def normalizedChartIdeal : Ideal (Ambient R) := Ideal.span (Set.range (normalizedChartRelations R A B j))

abbrev normalizedChartRing := Ambient R ⧸ normalizedChartIdeal R A B j

def normalizedChartVariable (i : Fin 3) : normalizedChartRing R A B j :=
  Ideal.Quotient.mk (normalizedChartIdeal R A B j) (X i)

private theorem chartQuotientRelation (i : Fin 2) :
    Ideal.Quotient.mk (normalizedChartIdeal R A B j) (normalizedChartRelations R A B j i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem normalizedChart_equation :
    Ideal.Quotient.mk (normalizedChartIdeal R A B j) (equation R A B) = 0 :=
  chartQuotientRelation R A B j 1

@[simp] theorem normalizedChartVariable_self : normalizedChartVariable R A B j j = 1 := by
  apply sub_eq_zero.mp
  have h := chartQuotientRelation R A B j 0
  change Ideal.Quotient.mk (normalizedChartIdeal R A B j) (X j - 1) = 0 at h
  simpa only [map_sub, map_one, normalizedChartVariable] using h

theorem normalizedChart_eval :
    eval₂Hom (algebraMap R (normalizedChartRing R A B j)) (normalizedChartVariable R A B j) =
      Ideal.Quotient.mk (normalizedChartIdeal R A B j) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact eval₂Hom_C _ _ _
  · intro i
    exact eval₂Hom_X' _ _ _

private def quotientToChart : normalizedChartRing R A B j →+* chartRing R A B j := by
  have h : normalizedChartIdeal R A B j ≤ RingHom.ker (chartEval R A B j) := by
    rw [normalizedChartIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change chartEval R A B j (X j - 1) = 0
      simp
    · exact chartEval_equation R A B j
  exact Ideal.Quotient.lift _ (chartEval R A B j) (fun _ ha => h ha)

/-- The original affine chart is exactly the quotient by the normalized coordinate and cubic. -/
def normalizedChartEquiv : chartRing R A B j ≃+* normalizedChartRing R A B j :=
  chartPresentation R A B j (algebraMap R _) (normalizedChartVariable R A B j)
    (normalizedChartVariable_self R A B j) (by
      rw [normalizedChart_eval]
      exact chartQuotientRelation R A B j 1)
    (quotientToChart R A B j) (by
      apply RingHom.ext
      intro r
      change chartEval R A B j (C r) = chartGround R A B j r
      exact chartEval_C R A B j r)
    (fun i => chartEval_X R A B j i)
    (by rw [normalizedChart_eval]; exact Ideal.Quotient.mk_surjective)

theorem normalizedChartEquiv_ground (r : R) : normalizedChartEquiv R A B j (chartGround R A B j r) =
    algebraMap R (normalizedChartRing R A B j) r :=
  chartDehomogenize_ground R A B j (algebraMap R (normalizedChartRing R A B j))
    (normalizedChartVariable R A B j) (normalizedChartVariable_self R A B j)
    (by rw [normalizedChart_eval]; exact normalizedChart_equation R A B j) r

theorem normalizedChartEquiv_symm_variable (i : Fin 3) :
    (normalizedChartEquiv R A B j).symm (normalizedChartVariable R A B j i) = chartCoordinate R A B j i :=
  chartEval_X R A B j i

/-- The original marked point in the two-equation affine quotient. -/
def normalizedMarkedEvaluation : normalizedChartRing R A B 1 →+* R :=
  (markChartEvaluation R A B).comp (normalizedChartEquiv R A B 1).symm.toRingHom

theorem normalizedMarkedEvaluation_variable (i : Fin 3) :
    normalizedMarkedEvaluation R A B (normalizedChartVariable R A B 1 i) = ![0, 1, 0] i := by
  change markChartEvaluation R A B ((normalizedChartEquiv R A B 1).symm (normalizedChartVariable R A B 1 i)) = _
  rw [normalizedChartEquiv_symm_variable, chartCoordinate, markChartEvaluation_fraction,
    markHomogeneousEvaluation_variable]

theorem normalizedMarkedEvaluation_ground (r : R) :
    normalizedMarkedEvaluation R A B (algebraMap R (normalizedChartRing R A B 1) r) = r := by
  change markChartEvaluation R A B ((normalizedChartEquiv R A B 1).symm (algebraMap R (normalizedChartRing R A B 1) r)) = r
  rw [← normalizedChartEquiv_ground R A B 1 r, RingEquiv.symm_apply_apply, markChartEvaluation_ground]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
