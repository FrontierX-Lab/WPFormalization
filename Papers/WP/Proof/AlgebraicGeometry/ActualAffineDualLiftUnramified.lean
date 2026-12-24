import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedRelativeDiagonal

/-! Unramifiedness of affine morphisms from uniqueness on geometric dual numbers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.DualTest

variable {X Y T : Scheme.{0}} (p : X ⟶ Y)

/-- The vertical dual-number points over each geometric base point form a subsingleton. -/
def UniqueLifts : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Y)
    (a b : Spec (CommRingCat.of K[ε]) ⟶ X),
    a ≫ p = Spec.algebraMap K K[ε] ≫ s → b ≫ p = Spec.algebraMap K K[ε] ≫ s → a = b

theorem pullback_unique (h : UniqueLifts p) (t : T ⟶ Y) : UniqueLifts (pullback.snd p t) := by
  intro K _ _ s a b ha hb
  apply pullback.hom_ext
  · apply h K (s ≫ t)
    · rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.assoc]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.assoc]
  exact ha.trans hb.symm

private theorem algebra_case {K A : Type} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A]
    (h : UniqueLifts (Spec.algebraMap K A)) : Algebra.FormallyUnramified K A := by
  have he (f : A →ₐ[K] K[ε]) :
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap K A =
        Spec.algebraMap K K[ε] ≫ 𝟙 _ := by
    rw [Category.comp_id]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  have hd (f g : A →ₐ[K] K[ε]) : f = g := by
    have hu := h K (𝟙 _) _ _ (he f) (he g)
    exact AlgHom.ext (fun a => ConcreteCategory.congr_hom (Spec.map_injective hu) a)
  let : Subsingleton (A →ₐ[K] K) := ⟨fun f g => AlgHom.ext fun a => by
    have hh := hd ((Algebra.ofId K K[ε]).comp f) ((Algebra.ofId K K[ε]).comp g)
    exact congrArg (fun m : A →ₐ[K] K[ε] => (m a).fst) hh⟩
  let f : A →ₐ[K] ((A →ₐ[K] K) → K) := AlgHom.pi fun a => a
  let e := AlgEquiv.ofBijective f
    (actualFiniteAffineDiagonal_evaluation_bijective (fun a b _ => hd a b))
  have : Algebra.Etale K A := Algebra.Etale.of_equiv e.symm
  infer_instance

private theorem spec_case {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [LocallyOfFiniteType (Spec.algebraMap R A)]
    (h : UniqueLifts (Spec.algebraMap R A)) : FormallyUnramified (Spec.algebraMap R A) := by
  have ht : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (Spec.algebraMap R A)))
  apply (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
  apply RingHom.formallyUnramified_algebraMap.mpr
  apply actualFormallyUnramified_of_geometricTensor
  intro K _ _ _
  let f := Spec.algebraMap R A
  let g := Spec.algebraMap R K
  let i := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    A →ₐ[R] K ⊗[R] A).toRingHom)
  let j := Spec.algebraMap K (K ⊗[R] A)
  have hc : IsPullback i j f g := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R K A)).flip
  apply algebra_case
  intro L _ _ s a b ha hb
  apply hc.hom_ext
  · apply h L (s ≫ g)
    · rw [Category.assoc, hc.w, ← Category.assoc, show a ≫ j = _ from ha, Category.assoc]
    rw [Category.assoc, hc.w, ← Category.assoc, show b ≫ j = _ from hb, Category.assoc]
  exact ha.trans hb.symm

private theorem affine_case {R : CommRingCat.{0}} (u : X ⟶ Spec R)
    [LocallyOfFiniteType u] [IsAffineHom u] (h : UniqueLifts u) : FormallyUnramified u := by
  let : IsAffine X := isAffine_of_isAffineHom u
  let A := Γ(X, ⊤)
  let m := Spec.preimage (X.isoSpec.inv ≫ u)
  let : Algebra R A := m.hom.toAlgebra
  have he : Spec.algebraMap R A = X.isoSpec.inv ≫ u := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.algebraMap R A) := by rw [he]; infer_instance
  apply (MorphismProperty.cancel_left_of_respectsIso @FormallyUnramified X.isoSpec.inv u).mp
  rw [← he]
  apply spec_case
  rw [he]
  intro K _ _ s a b ha hb
  apply (cancel_mono X.isoSpec.inv).mp
  exact h K s _ _ ((Category.assoc _ _ _).trans ha) ((Category.assoc _ _ _).trans hb)

/-- For affine morphisms locally of finite type, vertical dual-number uniqueness
over geometric points implies formal unramifiedness over an arbitrary base. -/
theorem unramified [IsAffineHom p] [LocallyOfFiniteType p] (h : UniqueLifts p) :
    FormallyUnramified p := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @FormallyUnramified) Y.affineCover).mpr
  intro i
  exact affine_case (pullback.snd p (Y.affineCover.f i))
    (pullback_unique p h (Y.affineCover.f i))

/-- In the universally injective case the same criterion gives a monomorphism. -/
theorem mono [IsAffineHom p] [LocallyOfFiniteType p] [UniversallyInjective p]
    (h : UniqueLifts p) : Mono p := by
  have := unramified p h
  let d := pullback.diagonal p
  have : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal p
  have hd : Surjective d := ((tfae_universallyInjective p).out 1 4).mp
    (inferInstance : UniversallyInjective p)
  apply (pullback.isIso_diagonal_iff p).mp
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top d
  exact TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr d.surjective)

end WP.AlgebraicGeometry.MarkedCurves.DualTest
