import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentLine
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedFirstBaseChange

/-! Change of coefficients on the actual conormal line of the infinity mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A B : R)

private abbrev I := markedChartIdeal R A B
private abbrev J := markedChartIdeal S (f A) (f B)

/-- Change of coefficients on the conormal line at the original infinity mark. -/
def markedCotangentBaseChange : (I A B).Cotangent →ₛₗ[f] (J f A B).Cotangent where
  toFun x := (markedCotangentLineEquiv S (f A) (f B)).symm (f (markedCotangentLineEquiv R A B x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' r x := by
    rw [map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]

theorem markedCotangentBaseChange_coordinates (x : (I A B).Cotangent) :
    markedCotangentLineEquiv S (f A) (f B) (markedCotangentBaseChange f A B x) =
      f (markedCotangentLineEquiv R A B x) :=
  LinearEquiv.apply_symm_apply _ _

private theorem markedCotangent_to_quotient_fst_zero (x : (I A B).Cotangent) :
    (markedChartFirstEquiv R A B ((I A B).cotangentToQuotientSquare x)).fst = 0 :=
  (markedFirstEquiv_cotangentIdeal_iff R A B _).mpr ((I A B).cotangentEquivIdeal x).property

/-- The semilinear base map is induced by the actual map of first marked neighborhoods. -/
theorem markedCotangentBaseChange_toQuotientSquare (x : (I A B).Cotangent) :
    (J f A B).cotangentToQuotientSquare (markedCotangentBaseChange f A B x) =
      markedChartFirstBaseChange f A B ((I A B).cotangentToQuotientSquare x) := by
  apply (markedChartFirstEquiv S (f A) (f B)).injective
  apply TrivSqZeroExt.ext
  · rw [markedCotangent_to_quotient_fst_zero, (markedChartFirstBaseChange_coordinates f A B _).1,
      markedCotangent_to_quotient_fst_zero, map_zero]
  · rw [← markedCotangentLineEquiv_apply, (markedChartFirstBaseChange_coordinates f A B _).2,
      ← markedCotangentLineEquiv_apply, markedCotangentBaseChange_coordinates]

/-- The class of the original marked parameter maps to the same parameter after base change. -/
theorem markedCotangentBaseChange_parameter :
    markedCotangentBaseChange f A B (markedCotangentParameter R A B) =
      markedCotangentParameter S (f A) (f B) := by
  apply (markedCotangentLineEquiv S (f A) (f B)).injective
  rw [markedCotangentBaseChange_coordinates, markedCotangentLineEquiv_parameter, map_one,
    markedCotangentLineEquiv_parameter]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
