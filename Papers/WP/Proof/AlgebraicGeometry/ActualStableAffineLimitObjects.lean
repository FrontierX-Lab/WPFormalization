import Papers.WP.Proof.AlgebraicGeometry.ActualStableFinitePresentation

/-! Objects of the stable marked groupoid descend to one stage of an
arbitrary cofiltered system of complex affine schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable {g n : ℕ}

private abbrev C := Spec (CommRingCat.of ℂ)

private theorem stage_ground (R : Type) [CommRing R] [Algebra ℂ R] (s : Finset R) :
    let A := affineFiniteCoefficientAlgebra ℂ R s
    LocallyOfFinitePresentation (Spec.algebraMap ℂ A) ∧
      baseMap ℂ R s ≫ Spec.algebraMap ℂ A = Spec.algebraMap ℂ R := by
  let A := affineFiniteCoefficientAlgebra ℂ R s
  have hf : Algebra.FiniteType ℂ A := Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet s)
  constructor
  · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp hf)
  · change Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    rw [← Spec.map_comp]
    rfl

set_option maxHeartbeats 1800000 in
-- Transport the model through the affine coordinate isomorphism and retain the ground map.
/-- Every stable curve over a complex affine scheme comes by pullback
from an affine test of finite presentation over the same ground field. -/
theorem ActualStableFinitePresentation.exists_affine_test
    (H : ActualStableFinitePresentation g n) {X : Scheme.{0}} [IsAffine X]
    (q : X ⟶ C) (F : StableMarkedCurveFamily X g n) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ C) (a : X ⟶ Y) (G : StableMarkedCurveFamily Y g n),
      IsAffine Y ∧ LocallyOfFinitePresentation p ∧ a ≫ p = q ∧
        Nonempty (F ⟶ cartesianStableFamily G a) := by
  let R := Γ(X, ⊤)
  let e := X.isoSpec
  let u := e.inv ≫ q
  let : Algebra ℂ R := (Spec.preimage u).hom.toAlgebra
  have hu : Spec.algebraMap ℂ R = u := Spec.map_preimage u
  obtain ⟨s, G, ⟨a⟩⟩ := H.objects R (cartesianStableFamily F e.inv)
  let p := Spec.algebraMap ℂ (affineFiniteCoefficientAlgebra ℂ R s)
  let v := baseMap ℂ R s
  have hp := stage_ground R s
  refine ⟨stageSpec ℂ R s, p, e.hom ≫ v, G, inferInstance, hp.1, ?_, ?_⟩
  · have hv : v ≫ p = u := hp.2.trans hu
    rw [Category.assoc, hv]
    exact e.hom_inv_id_assoc q
  · let b := ((cartesianStableFamilyComposition e.inv e.hom).app F ≪≫
      eqToIso (congrArg (cartesianStableFamily F) e.hom_inv_id) ≪≫
      cartesianStableFamilyIdentity.app F).inv
    exact ⟨b ≫ (cartesianStableFamilyFunctor e.hom).map a ≫
      (cartesianStableFamilyComposition v e.hom).hom.app G⟩

variable {I : Type} [Category.{0} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj C)
    (c : Cone D) (q : c.pt ⟶ C) (hq : ∀ i, c.π.app i ≫ t.app i = q)
    [∀ i, IsAffine (D.obj i)] (hc : IsLimit c)

include hq hc in
/-- Descent of objects holds even for affine transitions that do not
arise from subalgebra inclusions. -/
theorem ActualStableFinitePresentation.exists_object_at_stage
    (H : ActualStableFinitePresentation g n) (F : StableMarkedCurveFamily c.pt g n) :
    ∃ (i : I) (G : StableMarkedCurveFamily (D.obj i) g n),
      Nonempty (F ⟶ cartesianStableFamily G (c.π.app i)) := by
  let _ := Scheme.isAffine_of_isLimit c hc
  obtain ⟨Y, p, a, A, _, hp, ha, ⟨b⟩⟩ := H.exists_affine_test q F
  have h : c.π ≫ t = (Functor.const I).map (a ≫ p) := by
    ext i
    exact (hq i).trans ha.symm
  have _ {i j : I} (f : i ⟶ j) : IsAffineHom (D.map f) := by infer_instance
  obtain ⟨i, v, hv, _⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D t p c hc a h
  refine ⟨i, cartesianStableFamily A v, ⟨?_⟩⟩
  exact b ≫ (eqToIso (congrArg (cartesianStableFamily A) hv)).inv ≫
    (cartesianStableFamilyComposition v (c.π.app i)).inv.app A

end WP.AlgebraicGeometry.MarkedCurves
