import Papers.WP.Proof.External.Classical.ActualLineTwistCancellation
import Papers.WP.Proof.External.Classical.ActualClosedCutIdealEuler

/-!
# Nonunit coefficient supplied by a genuine closed ideal

On a frame meeting the closed subscheme the generator of its ideal
has nonzero coefficient, yet its restriction to the subscheme is zero.
This gives the needed nonunit even if there is no rational point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {X Y : Scheme.{0}}

private theorem transport_nonunit {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (e f : V ≃ₗ[R] R) (t : V) (hn : ¬ IsUnit (e t)) : ¬ IsUnit (f t) := by
  intro h
  obtain ⟨r, hr⟩ := (h.dvd : f t ∣ f (e.symm 1))
  have ht : e.symm 1 = r • t := by
    apply f.injective
    rw [hr, f.map_smul, smul_eq_mul, mul_comm]
  apply hn
  apply isUnit_iff_dvd_one.mpr
  exact ⟨r, by rw [← e.apply_symm_apply 1, ht, e.map_smul, smul_eq_mul, mul_comm]⟩

variable (a : Y ⟶ X) {D : X.Modules}
    (d : D ≅ ideal a) (W : X.Opens)
    (u : D.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))

include u in
/-- Under any linear coordinate isomorphism the dual section defined
by the actual ideal inclusion has a nonzero, noninvertible value. -/
theorem ideal_coefficient_nonunit [IsIntegral X] [IsIntegral Y] [Nonempty W]
    [Nonempty (a ⁻¹ᵁ W)] (E : HomSection X D (unit X) W ≃ₗ[Γ(X, W)] Γ(X, W)) :
    let f := d.hom ≫ inclusion a
    E (f.over W) ≠ 0 ∧ ¬ IsUnit (E (f.over W)) := by
  let f := d.hom ≫ inclusion a
  let R : HomSection X D (unit X) W ≃ₗ[Γ(X, W)] Γ(X, W) :=
    frameCoefficientEquiv X D (unit X) u le_rfl
  let z := (actualOpenFrameSections u le_rfl).symm 1
  have hz : z ≠ 0 := by
    apply (map_ne_zero_iff _ (actualOpenFrameSections u le_rfl).symm.injective).mpr
    exact one_ne_zero
  have hR : R (f.over W) = Scheme.Modules.Hom.app f W z := rfl
  have hi : Function.Injective (Scheme.Modules.Hom.app f W) :=
    app_injective ((SheafOfModules.toSheaf X.ringCatSheaf).map f) W
  constructor
  · intro h
    have h₀ := (map_eq_zero_iff E E.injective).mp h
    apply hz
    apply hi
    rw [← hR, h₀, map_zero, map_zero]
  · apply transport_nonunit R E
    intro h
    have ht : f ≫ WP.Geometry.SectionConormal.evaluation a = 0 := by
      rw [show f = d.hom ≫ inclusion a from rfl, Category.assoc,
        inclusion_evaluation, comp_zero]
    have h₀ : a.app W (R (f.over W)) = 0 := by
      rw [hR]
      refine (schemeHom_comp_apply f (WP.Geometry.SectionConormal.evaluation a) W z).symm.trans ?_
      rw [ht]
      rfl
    exact (h.map (a.app W).hom).ne_zero h₀

end WP.NefFoundations.NativeCuts
