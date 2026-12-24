import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! An infinitesimal criterion that tests étaleness on the base changes admitting
a section over a square-zero quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.EtaleTest

private theorem formallyEtale_of_lift {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] (h : ∀ {A : Type} [CommRing A] [Algebra R A] (I : Ideal A), I ^ 2 = ⊥ →
      (B →ₐ[R] (A ⧸ I)) → Algebra.Etale A (A ⊗[R] B)) : Algebra.FormallyEtale R B := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro A _ _ I hI
  let a := Algebra.TensorProduct.liftEquivRight R A B A
  let b := Algebra.TensorProduct.liftEquivRight R A B (A ⧸ I)
  let p := Ideal.Quotient.mkₐ R I
  let q := Ideal.Quotient.mkₐ A I
  have hw (u : A ⊗[R] B →ₐ[A] A) : b.symm (q.comp u) = p.comp (a.symm u) := rfl
  have hl (x : B →ₐ[R] A) : b (p.comp x) = q.comp (a x) := by
    apply b.symm.injective
    rw [hw, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  constructor
  · intro x y e
    have := h I hI (p.comp x)
    have hb := Algebra.FormallyEtale.iff_comp_bijective.mp
      (inferInstance : Algebra.FormallyEtale A (A ⊗[R] B)) I hI
    apply a.injective
    apply hb.1
    exact (hl x).symm.trans ((congrArg b e).trans (hl y))
  intro z
  have := h I hI z
  have hb := Algebra.FormallyEtale.iff_comp_bijective.mp
    (inferInstance : Algebra.FormallyEtale A (A ⊗[R] B)) I hI
  obtain ⟨w, hw'⟩ := hb.2 (b z)
  exact ⟨a.symm w, (hw w).symm.trans ((congrArg b.symm hw').trans
    (b.symm_apply_apply z))⟩

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y)

/-- Each affine test admitting a section modulo a square-zero ideal has étale pullback. -/
def Condition : Prop :=
  ∀ {A : Type} [CommRing A] (I : Ideal A), I ^ 2 = ⊥ →
    ∀ (s : Spec (CommRingCat.of A) ⟶ Y) (x : Spec (CommRingCat.of (A ⧸ I)) ⟶ X),
      x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s →
      ∀ {W : Scheme.{0}} (u : W ⟶ X) (v : W ⟶ Spec (CommRingCat.of A)),
        IsPullback u v f s → Etale v

theorem base_change (h : Condition f) (g : Z ⟶ Y) : Condition (pullback.snd f g) := by
  intro A _ I hI s x hX W u v hu
  apply h I hI (s ≫ g) (x ≫ pullback.fst f g) _ _ _ (hu.paste_horiz
    (IsPullback.of_hasPullback _ _))
  rw [Category.assoc, pullback.condition, ← Category.assoc, hX, Category.assoc]

theorem restriction (h : Condition f) (i : Z ⟶ X) [IsOpenImmersion i] :
    Condition (i ≫ f) := by
  intro A _ I hI s x hX W u v hu
  have hv := h I hI s (x ≫ i) ((Category.assoc _ _ _).trans hX) _ _
    (IsPullback.of_hasPullback _ _)
  let k := pullback.lift (u ≫ i) v ((Category.assoc _ _ _).trans hu.w)
  have hk : k ≫ pullback.fst f s = u ≫ i := pullback.lift_fst _ _ _
  have ht : k ≫ pullback.snd f s = v := pullback.lift_snd _ _ _
  have hcart : IsPullback u k i (pullback.fst f s) := by
    apply IsPullback.of_bot _ hk.symm (IsPullback.of_hasPullback _ _)
    rw [ht]
    exact hu
  have : IsOpenImmersion k := MorphismProperty.of_isPullback hcart inferInstance
  rw [← ht]
  infer_instance

private theorem affine_case {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [LocallyOfFinitePresentation (Spec.algebraMap R B)]
    (h : Condition (Spec.algebraMap R B)) : Etale (Spec.algebraMap R B) := by
  have hp : Algebra.FinitePresentation R B := RingHom.finitePresentation_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp
      (inferInstance : LocallyOfFinitePresentation (Spec.algebraMap R B)))
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  apply RingHom.etale_algebraMap.mpr
  refine (Algebra.etale_iff _ _).mpr ⟨formallyEtale_of_lift ?_, hp⟩
  intro A _ _ I hI z
  have hw : Spec.map (CommRingCat.ofHom z.toRingHom) ≫ Spec.algebraMap R B =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap R A := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact z.commutes
  have hpb := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R A B)).flip
  have ht : Etale (Spec.algebraMap A (A ⊗[R] B)) := h I hI _ _ hw _ _ hpb
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ht)

private theorem both_affine {R B : CommRingCat.{0}} (p : Spec B ⟶ Spec R)
    [LocallyOfFinitePresentation p] (h : Condition p) : Etale p := by
  let m := Spec.preimage p
  let : Algebra R B := m.hom.toAlgebra
  have he : Spec.algebraMap R B = p := Spec.map_preimage _
  have hp : LocallyOfFinitePresentation (Spec.algebraMap R B) := by
    rw [he]
    infer_instance
  rw [← he]
  apply affine_case
  rw [he]
  exact h

private theorem over_affine {R : CommRingCat.{0}} (p : X ⟶ Spec R)
    [LocallyOfFinitePresentation p] (h : Condition p) : Etale p := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) X.affineCover).mpr
  intro i
  exact both_affine (X.affineCover.f i ≫ p) (restriction p h _)

/-- Local finite presentation and the restricted test suffice on arbitrary schemes. -/
theorem etale [LocallyOfFinitePresentation f] (h : Condition f) : Etale f := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) Y.affineCover).mpr
  intro i
  exact over_affine (pullback.snd f (Y.affineCover.f i)) (base_change f h (Y.affineCover.f i))

end WP.AlgebraicGeometry.EtaleTest
