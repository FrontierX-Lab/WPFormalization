import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartCoefficientMap
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedFirstNeighbourhood

/-! Change of coefficients on the first neighborhood of the original mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped DualNumber WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : R)

private abbrev originalQuotient := Ideal.Quotient.mk ((markedChartIdeal R A B) ^ 2)
private abbrev changedQuotient := Ideal.Quotient.mk ((markedChartIdeal S (f A) (f B)) ^ 2)

private theorem markedChartCoefficientMap_square :
    (markedChartIdeal R A B) ^ 2 ≤ RingHom.ker
      ((changedQuotient f A B).comp (normalizedChartCoefficientMap f A B 1)) := by
  have h (x : normalizedChartRing R A B 1) (hx : x ∈ markedChartIdeal R A B) :
      normalizedChartCoefficientMap f A B 1 x ∈ markedChartIdeal S (f A) (f B) := by
    change normalizedMarkedEvaluation S (f A) (f B) (normalizedChartCoefficientMap f A B 1 x) = 0
    have he := RingHom.congr_fun (normalizedMarkedEvaluation_comp_coefficientMap f A B) x
    change normalizedMarkedEvaluation S (f A) (f B) (normalizedChartCoefficientMap f A B 1 x) =
      f (normalizedMarkedEvaluation R A B x) at he
    change normalizedMarkedEvaluation R A B x = 0 at hx
    rw [he, hx, map_zero]
  rw [pow_two, Ideal.mul_le]
  intro x hx y hy
  change changedQuotient f A B (normalizedChartCoefficientMap f A B 1 (x * y)) = 0
  rw [map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_two]
  exact Ideal.mul_mem_mul (h x hx) (h y hy)

/-- The map of quotients by the square of the actual marked ideal. -/
def markedChartFirstBaseChange :
    MarkedChartFirstRing R A B →+* MarkedChartFirstRing S (f A) (f B) :=
  Ideal.Quotient.lift _ _ (fun _ h => markedChartCoefficientMap_square f A B h)

theorem markedChartFirstBaseChange_ground (r : R) :
    markedChartFirstBaseChange f A B (algebraMap R (MarkedChartFirstRing R A B) r) =
      algebraMap S (MarkedChartFirstRing S (f A) (f B)) (f r) := by
  change changedQuotient f A B
    (normalizedChartCoefficientMap f A B 1 (algebraMap R (normalizedChartRing R A B 1) r)) = _
  rw [normalizedChartCoefficientMap_ground]
  rfl

theorem markedChartFirstBaseChange_variable (i : Fin 3) :
    markedChartFirstBaseChange f A B (originalQuotient A B (normalizedChartVariable R A B 1 i)) =
      changedQuotient f A B (normalizedChartVariable S (f A) (f B) 1 i) := by
  change changedQuotient f A B
    (normalizedChartCoefficientMap f A B 1 (normalizedChartVariable R A B 1 i)) = _
  rw [normalizedChartCoefficientMap_variable]

private def mapDualCoefficients : DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f x.fst y.fst
    · change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
      rw [map_add, map_mul, map_mul]
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)

private theorem markedFirstBaseChange_in_dual_coordinates :
    ((markedChartFirstEquiv S (f A) (f B)).toRingHom.comp (markedChartFirstBaseChange f A B)).comp
      (markedChartFirstEquiv R A B).symm.toRingHom = mapDualCoefficients f := by
  let e := markedChartFirstEquiv R A B
  let e' := markedChartFirstEquiv S (f A) (f B)
  apply DualNumber.ringHom_ext
  · apply RingHom.ext
    intro r
    change e' (markedChartFirstBaseChange f A B (e.symm (algebraMap R (DualNumber R) r))) =
      mapDualCoefficients f (algebraMap R (DualNumber R) r)
    rw [AlgEquiv.commutes, markedChartFirstBaseChange_ground, AlgEquiv.commutes]
    exact TrivSqZeroExt.ext rfl (map_zero f).symm
  · have h : e.symm DualNumber.eps =
        originalQuotient A B (normalizedChartVariable R A B 1 0) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (markedChartFirstEquiv_parameter R A B).symm
    change e' (markedChartFirstBaseChange f A B (e.symm DualNumber.eps)) =
      mapDualCoefficients f DualNumber.eps
    rw [h, markedChartFirstBaseChange_variable, markedChartFirstEquiv_parameter]
    exact TrivSqZeroExt.ext (map_zero f).symm (map_one f).symm

/-- In the actual marked parameter, the two infinitesimal coefficients change by the base map. -/
theorem markedChartFirstBaseChange_coordinates (x : MarkedChartFirstRing R A B) :
    (markedChartFirstEquiv S (f A) (f B) (markedChartFirstBaseChange f A B x)).fst =
      f (markedChartFirstEquiv R A B x).fst ∧
    (markedChartFirstEquiv S (f A) (f B) (markedChartFirstBaseChange f A B x)).snd =
      f (markedChartFirstEquiv R A B x).snd := by
  have h := RingHom.congr_fun (markedFirstBaseChange_in_dual_coordinates f A B)
    (markedChartFirstEquiv R A B x)
  change (markedChartFirstEquiv S (f A) (f B))
    (markedChartFirstBaseChange f A B
      ((markedChartFirstEquiv R A B).symm (markedChartFirstEquiv R A B x))) =
    mapDualCoefficients f (markedChartFirstEquiv R A B x) at h
  rw [AlgEquiv.symm_apply_apply] at h
  exact ⟨congrArg TrivSqZeroExt.fst h, congrArg TrivSqZeroExt.snd h⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
