import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentLine
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedFirstRescaling

/-! The weighted action on the actual marked cotangent line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped DualNumber WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R) (u : Rˣ)

private abbrev A' := (u : R) ^ 4 * A
private abbrev B' := (u : R) ^ 6 * B
private abbrev I := markedChartIdeal R A B
private abbrev I' := markedChartIdeal R (A' R A u) (B' R B u)

private theorem markedChartFirstRescale_cotangentIdeal
    (x : MarkedChartFirstRing R (A' R A u) (B' R B u)) (hx : x ∈ (I' R A B u).cotangentIdeal) :
    markedChartFirstRescale R A B u x ∈ (I R A B).cotangentIdeal := by
  apply (markedFirstEquiv_cotangentIdeal_iff R A B _).mp
  rw [markedChartFirstRescale_fst]
  exact (markedFirstEquiv_cotangentIdeal_iff R (A' R A u) (B' R B u) x).mpr hx

private def markedCotangentIdealPullback :
    (I' R A B u).cotangentIdeal.restrictScalars R →ₗ[R] (I R A
      B).cotangentIdeal.restrictScalars R :=
  ((markedChartFirstRescale R A B u).toLinearMap.comp
    ((I' R A B u).cotangentIdeal.restrictScalars R).subtype).codRestrict
    ((I R A B).cotangentIdeal.restrictScalars R)
    (fun x => markedChartFirstRescale_cotangentIdeal R A B u x.val x.property)

/-- The original projective unit change pulls back the actual marked conormal quotient. -/
def markedCotangentPullback : (I' R A B u).Cotangent →ₗ[R] (I R A B).Cotangent :=
  ((I R A B).cotangentEquivIdeal.restrictScalars R).symm.toLinearMap.comp
    ((markedCotangentIdealPullback R A B u).comp
      ((I' R A B u).cotangentEquivIdeal.restrictScalars R).toLinearMap)

theorem markedCotangentPullback_toQuotientSquare (x : (I' R A B u).Cotangent) :
    (I R A B).cotangentToQuotientSquare (markedCotangentPullback R A B u x) =
      markedChartFirstRescale R A B u ((I' R A B u).cotangentToQuotientSquare x) := by
  let e := (I R A B).cotangentEquivIdeal.restrictScalars R
  let t := (I' R A B u).cotangentEquivIdeal.restrictScalars R
  let h := markedCotangentIdealPullback R A B u
  change (e (e.symm (h (t x)))).val = (h (t x)).val
  rw [LinearEquiv.apply_symm_apply]

/-- The original unit rescales the marked conormal generator by its inverse. -/
theorem markedCotangentPullback_parameter :
    markedCotangentLineEquiv R A B (markedCotangentPullback R A B u
      (markedCotangentParameter R (A' R A u) (B' R B u))) = (↑u⁻¹ : R) := by
  rw [markedCotangentLineEquiv_apply, markedCotangentPullback_toQuotientSquare,
    markedCotangentParameter, Ideal.toCotangent_to_quotient_square,
    Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk]
  have h := congrArg TrivSqZeroExt.snd (markedChartFirstRescale_parameter R A B u)
  simpa only [← Algebra.smul_def, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul,
    mul_one] using h

/-- The actual cotangent pullback has inverse-unit weight in the marked trivializations. -/
theorem markedCotangentPullback_coordinates (x : (I' R A B u).Cotangent) :
    markedCotangentLineEquiv R A B (markedCotangentPullback R A B u x) =
      (↑u⁻¹ : R) * markedCotangentLineEquiv R (A' R A u) (B' R B u) x := by
  let e := markedCotangentLineEquiv R (A' R A u) (B' R B u)
  let p := markedCotangentParameter R (A' R A u) (B' R B u)
  let r := e x
  have h : r • p = x := by
    apply e.injective
    rw [map_smul]
    change r • markedCotangentLineEquiv R (A' R A u) (B' R B u) p = r
    rw [markedCotangentLineEquiv_parameter, smul_eq_mul, mul_one]
  calc
    _ = markedCotangentLineEquiv R A B (markedCotangentPullback R A B u (r • p)) := by rw [h]
    _ = r * (↑u⁻¹ : R) := by
      rw [map_smul, map_smul, markedCotangentPullback_parameter, smul_eq_mul]
    _ = _ := mul_comm _ _

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
