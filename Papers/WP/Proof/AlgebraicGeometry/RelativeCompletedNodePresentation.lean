import Papers.WP.Proof.AlgebraicGeometry.RelativeCompleteLocalNodeSplitFibre
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletionFlat
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeCoefficientEquiv

/-! A split node of the closed fibre gives the formal hypersurface over the actual completed base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
  [IsNoetherianRing R] [IsNoetherianRing B]

/-- The split-node presentation of the original closed fibre, with its original base coefficients, yields the actual relative complete local hypersurface. -/
theorem relativeCompletedNodePresentation_of_originalFibre (f : R →+* B) [IsLocalHom f]
    (hflat : f.Flat) (hfinite : f.EssFiniteType) :
    let Rc := AdicCompletion (maximalIdeal R) R
    let Bc := AdicCompletion (maximalIdeal B) B
    let G := adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal B) (map_maximalIdeal_le f)
    let J := (maximalIdeal Rc).map G
    letI : Algebra Rc Bc := G.toAlgebra
    ∀ (e : SplitNodeFormalRing (ResidueField R) ≃+* Bc ⧸ J)
      (_ : ∀ r : R, e (Ideal.Quotient.mk _ (MvPowerSeries.C (residue R r))) =
        Ideal.Quotient.mk J (G (algebraMap R Rc r))),
      ∃ h ∈ maximalIdeal Rc, Nonempty ((MvPowerSeries (Fin 2) Rc ⧸
        Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C h}) ≃ₐ[Rc] Bc) := by
  intro Rc Bc G J e hcoeff
  let : Algebra Rc Bc := G.toAlgebra
  let : IsNoetherianRing Rc := noetherianLocalCompletion_of_noetherian R
  let : IsNoetherianRing Bc := noetherianLocalCompletion_of_noetherian B
  let : Module.Flat Rc Bc := RingHom.flat_algebraMap_iff.mp (relativeLocalCompletionMap_flat f hflat hfinite)
  let : IsLocalHom (algebraMap Rc Bc) := localCompletionMap_isLocalHom f
  let θ : ResidueField R ≃+* ResidueField Rc := RingEquiv.ofBijective (ResidueField.map (algebraMap R Rc))
    (AdicCompletion.residueField_map_bijective R)
  let e' : SplitNodeFormalRing (ResidueField Rc) ≃ₐ[Rc] Bc ⧸ J := {
    __ := (splitNodeFormalRing_coeffEquiv θ.symm).trans e
    commutes' := by
      intro a
      obtain ⟨r, hr⟩ := θ.surjective (residue Rc a)
      obtain ⟨r, rfl⟩ := residue_surjective r
      have hθ : θ (residue R r) = residue Rc (algebraMap R Rc r) := ResidueField.map_residue _ _
      have hrClose : a - algebraMap R Rc r ∈ maximalIdeal Rc := by
        apply (residue_eq_zero_iff _).mp
        rw [map_sub, ← hθ, hr, sub_self]
      let I : Ideal (MvPowerSeries (Fin 2) (ResidueField Rc)) := Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}
      change ((splitNodeFormalRing_coeffEquiv θ.symm).trans e)
        (algebraMap Rc (MvPowerSeries (Fin 2) (ResidueField Rc) ⧸ I) a) = algebraMap Rc (Bc ⧸ J) a
      rw [RingEquiv.trans_apply, Ideal.Quotient.alg_map_eq Rc I, Ideal.Quotient.alg_map_eq Rc J,
        RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.algebraMap_apply]
      change e (splitNodeFormalRing_coeffEquiv θ.symm (Ideal.Quotient.mk _ (MvPowerSeries.C (residue Rc a)))) =
        Ideal.Quotient.mk J (G a)
      rw [← hr, splitNodeFormalRing_coeffEquiv_mk_C, RingEquiv.symm_apply_apply, hcoeff]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem G (sub_mem_comm_iff.mp hrClose)
  }
  exact completeLocalNodalPresentation_of_splitNode e'

end WP.AlgebraicGeometry
