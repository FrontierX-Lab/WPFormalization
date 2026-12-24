import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedFirstNeighbourhood
import Mathlib.RingTheory.Ideal.Cotangent

/-! The actual line of first-order cotangent vectors of the original mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped DualNumber WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R)

private abbrev I := markedChartIdeal R A B
private abbrev Q := MarkedChartFirstRing R A B
private abbrev J := (I R A B).cotangentIdeal

theorem markedFirstEquiv_cotangentIdeal_iff (x : Q R A B) :
    (markedChartFirstEquiv R A B x).fst = 0 ↔ x ∈ J R A B := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [markedChartFirstEquiv_fst_quotient, Ideal.mk_mem_cotangentIdeal]
  rfl

private def markedCotangentIdealLinearMap : (J R A B).restrictScalars R →ₗ[R] R where
  toFun x := (markedChartFirstEquiv R A B x).snd
  map_add' x y := by
    change (markedChartFirstEquiv R A B (x.val + y.val)).snd =
      (markedChartFirstEquiv R A B x.val).snd + (markedChartFirstEquiv R A B y.val).snd
    rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by
    change (markedChartFirstEquiv R A B (r • x.val)).snd = r • (markedChartFirstEquiv R A B x.val).snd
    rw [show markedChartFirstEquiv R A B (r • x.val) = r • markedChartFirstEquiv R A B x.val from
      (markedChartFirstEquiv R A B).toLinearEquiv.map_smul r x.val, TrivSqZeroExt.snd_smul]

private theorem markedCotangentIdealLinearMap_bijective :
    Function.Bijective (markedCotangentIdealLinearMap R A B) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (markedChartFirstEquiv R A B).injective
    apply TrivSqZeroExt.ext
    · exact ((markedFirstEquiv_cotangentIdeal_iff R A B x.val).mpr x.property).trans
        ((markedFirstEquiv_cotangentIdeal_iff R A B y.val).mpr y.property).symm
    · exact h
  · intro r
    let x := (markedChartFirstEquiv R A B).symm (TrivSqZeroExt.inr r)
    have hx : x ∈ J R A B := by
      apply (markedFirstEquiv_cotangentIdeal_iff R A B x).mp
      dsimp only [x]
      rw [AlgEquiv.apply_symm_apply, TrivSqZeroExt.fst_inr]
    refine ⟨⟨x, hx⟩, ?_⟩
    change (markedChartFirstEquiv R A B x).snd = r
    dsimp only [x]
    rw [AlgEquiv.apply_symm_apply, TrivSqZeroExt.snd_inr]

/-- The actual marked conormal quotient over the original coefficient ring is free of rank one. -/
def markedCotangentLineEquiv : (I R A B).Cotangent ≃ₗ[R] R :=
  ((I R A B).cotangentEquivIdeal.restrictScalars R).trans
    (LinearEquiv.ofBijective (markedCotangentIdealLinearMap R A B)
      (markedCotangentIdealLinearMap_bijective R A B))

theorem markedCotangentLineEquiv_apply (x : (I R A B).Cotangent) :
    markedCotangentLineEquiv R A B x =
      (markedChartFirstEquiv R A B ((I R A B).cotangentToQuotientSquare x)).snd := rfl

/-- The class of the original marked parameter in the actual conormal quotient. -/
def markedCotangentParameter : (I R A B).Cotangent :=
  (I R A B).toCotangent ⟨normalizedChartVariable R A B 1 0, by
    change normalizedMarkedEvaluation R A B (normalizedChartVariable R A B 1 0) = 0
    exact normalizedMarkedEvaluation_variable R A B 0⟩

/-- The actual original parameter is the generator of the conormal line. -/
theorem markedCotangentLineEquiv_parameter :
    markedCotangentLineEquiv R A B (markedCotangentParameter R A B) = 1 := by
  change (markedChartFirstEquiv R A B
    ((I R A B).cotangentToQuotientSquare (markedCotangentParameter R A B))).snd = 1
  rw [markedCotangentParameter, Ideal.toCotangent_to_quotient_square]
  change (markedChartFirstEquiv R A B
    (Ideal.Quotient.mk ((I R A B) ^ 2) (normalizedChartVariable R A B 1 0))).snd = 1
  rw [markedChartFirstEquiv_parameter]
  exact DualNumber.snd_eps

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
