import Papers.WP.Proof.AlgebraicGeometry.ActualSocleGlobalLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineLifting

/-! Read local lifts over the actual affine scheme as pointed algebra charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (x : A)

local notation "R" => A ⧸ Ideal.span (singleton x : Set A)

set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 950000 in
-- Transport three affine schemes and both arrows of the original Cartesian square.
theorem local_rings [Algebra R B] [IsScalarTower A R B]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    (e : X ≅ Spec (CommRingCat.of B)) (he : Spec.algebraMap R B = e.inv ≫ q)
    (H : ∀ z, PencilSlice.AffineLift.At (sp (Ideal.Quotient.mk (Ideal.span {x}))) q z) :
    LocalLifts x B := by
  intro n hn
  let y : Spec (CommRingCat.of B) := ⟨n, hn⟩
  obtain ⟨V, Z, j, v, p, i, hv, hj, hV, hZ, hp, hi⟩ := H (e.inv y)
  let D := Scheme.Γ.obj (Opposite.op Z)
  let E := Scheme.Γ.obj (Opposite.op V)
  let a := (Spec.preimage (Z.isoSpec.inv ≫ p)).hom
  let b := (Spec.preimage (V.isoSpec.inv ≫ j ≫ e.hom)).hom
  let r := (Spec.preimage (V.isoSpec.inv ≫ i ≫ Z.isoSpec.hom)).hom
  have ha : sp a = Z.isoSpec.inv ≫ p := Spec.map_preimage _
  have hb : sp b = V.isoSpec.inv ≫ j ≫ e.hom := Spec.map_preimage _
  have hr : sp r = V.isoSpec.inv ≫ i ≫ Z.isoSpec.hom := Spec.map_preimage _
  let _ : Algebra A D := a.toAlgebra
  have hfa : Flat (sp a) := by rw [ha]; infer_instance
  let _ : Module.Flat A D := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hfa)
  have hfb : Flat (sp b) := by rw [hb]; infer_instance
  let w := V.isoSpec.hom v
  have hw : sp b w = y := by
    rw [hb]
    change (V.isoSpec.hom ≫ V.isoSpec.inv ≫ j ≫ e.hom) v = y
    rw [Iso.hom_inv_id_assoc, Scheme.Hom.comp_apply, hv]
    change (e.inv ≫ e.hom) y = y
    rw [Iso.inv_hom_id]
    rfl
  let t := b.comp (algebraMap R B)
  have ht : sp t = V.isoSpec.inv ≫ j ≫ q := by
    change Spec.map (CommRingCat.ofHom (algebraMap R B) ≫ CommRingCat.ofHom b) = _
    rw [Spec.map_comp]
    change sp b ≫ Spec.algebraMap R B = _
    rw [hb, he]
    simp
  have h : IsPullback (sp r) (sp t) (sp a) (sp (Ideal.Quotient.mk (Ideal.span {x}))) := by
    rw [hr, ht, ha]
    apply hi.of_iso V.isoSpec Z.isoSpec (Iso.refl _) (Iso.refl _)
    all_goals simp
  obtain ⟨hs, hk⟩ := quotient_properties _ _ _ _ h
  refine ⟨D, E, inferInstance, inferInstance, inferInstance, inferInstance, b, r,
    (show PrimeSpectrum E from w).asIdeal, (HasRingHomProperty.Spec_iff (P := @Flat)).mp hfb,
    hs, (show PrimeSpectrum E from w).isPrime.ne_top, ?_, ?_, hk⟩
  · exact (congrArg (fun z : PrimeSpectrum B => z.asIdeal) hw).symm.le
  · have h' := h.w
    unfold sp at h'
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h'
    intro c
    rw [IsScalarTower.algebraMap_apply A R B]
    exact ConcreteCategory.congr_hom h' c

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
