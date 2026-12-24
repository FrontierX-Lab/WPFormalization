import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap

/-! The actual maximal-adic completion of a Noetherian local ring is Noetherian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing MvPolynomial

namespace WP.AlgebraicGeometry

/-- Finite maximal-ideal generators yield a surjective formal power-series map onto the actual maximal-adic completion. -/
theorem noetherianLocalCompletion_of_noetherian (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := by
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Ideal.fg_of_isNoetherianRing (maximalIdeal R))
  let P := MvPolynomial (Fin n) R
  let I := idealOfVars (Fin n) R
  let E := AdicCompletion I P
  let B := AdicCompletion (maximalIdeal R) R
  let ev : P →+* R := eval v
  have hev : I.map ev = maximalIdeal R := by
    change (Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin n)))).map ev = maximalIdeal R
    rw [Ideal.map_span, ← Set.range_comp]
    have hFun : ev ∘ MvPolynomial.X = v := funext fun i => eval_X i
    rw [hFun]
    exact hv
  let φ : E →+* B := adicCompletionMap_of_map_le ev I (maximalIdeal R) hev.le
  have hcomm := adicCompletionMap_of_map_le_comp_algebraMap ev I (maximalIdeal R) hev.le
  let J := I.map (algebraMap P E)
  have hφ : J.map φ = maximalIdeal B := by
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, hev, AdicCompletion.maximalIdeal_eq_map]
  let : IsPrecomplete J E := (AdicCompletion.isAdicComplete_self I (idealOfVars_fg (Fin n) R)).toIsPrecomplete
  let : IsHausdorff (J.map φ) B := hφ.symm ▸ (inferInstance : IsHausdorff (maximalIdeal B) B)
  have hsurj : Function.Surjective φ := by
    apply surjective_of_mk_map_comp_surjective (I := J)
    rw [hφ]
    intro z
    obtain ⟨b, hb⟩ := (AdicCompletion.residueField_map_bijective R).2 z
    obtain ⟨r, rfl⟩ := residue_surjective b
    refine ⟨algebraMap P E (MvPolynomial.C r), ?_⟩
    have hC := RingHom.congr_fun hcomm (MvPolynomial.C r)
    change φ (algebraMap P E (MvPolynomial.C r)) = algebraMap R B (ev (MvPolynomial.C r)) at hC
    change residue B (φ (algebraMap P E (MvPolynomial.C r))) = z
    rw [hC, show ev (MvPolynomial.C r) = r from eval_C _, ← ResidueField.map_residue]
    exact hb
  let F := φ.comp (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv.toRingHom
  exact isNoetherianRing_of_surjective _ _ F (hsurj.comp (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).surjective)

end WP.AlgebraicGeometry
