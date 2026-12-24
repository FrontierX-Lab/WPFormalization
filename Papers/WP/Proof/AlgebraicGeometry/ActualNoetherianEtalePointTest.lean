import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartInfinitesimalCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineChartRingReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! A square-zero chart test on locally Noetherian bases can be made
entirely with Noetherian affine test rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.EtaleTest

private theorem noetherianFactor {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
    [IsNoetherianRing R] [Algebra R A] [Algebra R B] [Algebra.FiniteType R B]
    (I : Ideal A) (hI : I ^ 2 = ⊥) (v : B →ₐ[R] A ⧸ I) :
    ∃ (U : Subalgebra R A) (_ : IsNoetherianRing U) (J : Ideal U),
      J ^ 2 = ⊥ ∧ Nonempty (B →ₐ[R] U ⧸ J) := by
  classical
  obtain ⟨T,hT,ht⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := R) (A := B))
  choose a ha using fun b : B => Ideal.Quotient.mk_surjective (v b)
  let U := Algebra.adjoin R (a '' T)
  have hU : U.FG := Subalgebra.fg_def.mpr ⟨_,hT.image a,rfl⟩
  let u := (Ideal.Quotient.mkₐ R I).comp U.val
  have hl : (⊤ : Subalgebra R B) ≤ u.range.comap v := by
    rw [← ht]
    apply Algebra.adjoin_le
    intro b hb
    exact ⟨⟨a b,Algebra.subset_adjoin ⟨b,hb,rfl⟩⟩,ha b⟩
  let w := v.codRestrict u.range (fun b => hl (show b ∈ (⊤ : Subalgebra R B) from trivial))
  refine ⟨U,isNoetherianRing_of_fg hU,RingHom.ker u,?_,
    ⟨(Ideal.quotientKerEquivRange u).symm.toAlgHom.comp w⟩⟩
  have he : RingHom.ker u = Ideal.comap U.val I := by
    ext b
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [he]
  apply eq_bot_iff.mpr
  refine (Ideal.le_comap_pow U.val 2).trans ?_
  rw [hI]
  intro b hb
  exact Subtype.ext (show (b : A) = 0 from hb)

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y)

/-- Only Noetherian affine tests with a section of the comparison after
passing to a square-zero quotient. -/
def NoetherianCondition : Prop :=
  ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), I ^ 2 = ⊥ →
    ∀ (s : Spec (CommRingCat.of A) ⟶ Y) (x : Spec (CommRingCat.of (A ⧸ I)) ⟶ X),
      x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s →
      ∀ {W : Scheme.{0}} (u : W ⟶ X) (v : W ⟶ Spec (CommRingCat.of A)),
        IsPullback u v f s → Etale v

private theorem noetherian_base_change (h : NoetherianCondition f) (g : Z ⟶ Y) :
    NoetherianCondition (pullback.snd f g) := by
  intro A _ _ I hI s x hX W u v hu
  apply h I hI (s ≫ g) (x ≫ pullback.fst f g) _ _ _ (hu.paste_horiz
    (IsPullback.of_hasPullback _ _))
  rw [Category.assoc, pullback.condition, ← Category.assoc, hX, Category.assoc]

private theorem noetherian_restriction (h : NoetherianCondition f) (i : Z ⟶ X)
    [IsOpenImmersion i] : NoetherianCondition (i ≫ f) := by
  intro A _ _ I hI s x hX W u v hu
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

private theorem factor_etale {W U : Scheme.{0}} {u : W ⟶ X} {v : W ⟶ Z}
    (a : Z ⟶ U) (b : U ⟶ Y) (h : IsPullback u v f (a ≫ b))
    [Etale (pullback.snd f b)] : Etale v := by
  let k := pullback.lift u (v ≫ a) (by rw [Category.assoc]; exact h.w)
  have hp : IsPullback k v (pullback.snd f b) a := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f b)
    rw [show k ≫ pullback.fst f b = u from pullback.lift_fst _ _ _]
    exact h
  exact MorphismProperty.of_isPullback hp inferInstance

private theorem square {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R A] [Algebra R B] (I : Ideal A) (z : B →ₐ[R] A ⧸ I) :
    Spec.map (CommRingCat.ofHom z.toRingHom) ≫ Spec.algebraMap R B =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap R A := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact z.commutes

private theorem noetherian_affine {R B : Type} [CommRing R] [CommRing B]
    [IsNoetherianRing R] [Algebra R B] [LocallyOfFinitePresentation (Spec.algebraMap R B)]
    (h : NoetherianCondition (Spec.algebraMap R B)) : Condition (Spec.algebraMap R B) := by
  have : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (Spec.algebraMap R B)))
  intro A _ I hI s x hx W u v hu
  let _ : Algebra R A := actualAffineMapAlgebra s
  have he : Spec.algebraMap R A = s := actualAffineMapAlgebra_SpecMap s
  have hX : x ≫ Spec.algebraMap R B = Spec.algebraMap R (A ⧸ I) := by
    rw [hx,← he]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  obtain ⟨U,_,J,hJ,⟨z⟩⟩ := noetherianFactor I hI (actualAffineOverAlgHom x hX)
  have := h J hJ (Spec.algebraMap R U) _ (square J z) _ _ (IsPullback.of_hasPullback _ _)
  refine factor_etale (u := u) (Spec.algebraMap R B) (Spec.map (CommRingCat.ofHom U.val.toRingHom))
    (Spec.algebraMap R U) ?_
  have hU : Spec.map (CommRingCat.ofHom U.val.toRingHom) ≫ Spec.algebraMap R U = s := by
    rw [← he]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  rw [hU]
  exact hu

private theorem both {R B : CommRingCat.{0}} (hy : IsLocallyNoetherian (Spec R))
    (p : Spec B ⟶ Spec R)
    [LocallyOfFinitePresentation p] (h : NoetherianCondition p) : Etale p := by
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp hy
  let _ := actualAffineMapAlgebra p
  have he : Spec.algebraMap R B = p := actualAffineMapAlgebra_SpecMap p
  have : LocallyOfFinitePresentation (Spec.algebraMap R B) := he.symm ▸
    inferInstanceAs (LocallyOfFinitePresentation p)
  apply etale
  rw [← he]
  apply noetherian_affine
  rw [he]
  exact h

/-- The Noetherian square-zero test suffices for étaleness of locally
finitely presented morphisms over locally Noetherian schemes. -/
theorem etale_of_noetherianCondition [IsLocallyNoetherian Y] [LocallyOfFinitePresentation f]
    (h : NoetherianCondition f) : Etale f := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) Y.affineCover).mpr
  intro i
  let D := pullback f (Y.affineCover.f i)
  let p := pullback.snd f (Y.affineCover.f i)
  have hy : IsLocallyNoetherian (Y.affineCover.X i) :=
    LocallyOfFiniteType.isLocallyNoetherian (Y.affineCover.f i)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) D.affineCover).mpr
  intro j
  exact both hy (D.affineCover.f j ≫ p)
    (noetherian_restriction p (noetherian_base_change f h _) _)

end WP.AlgebraicGeometry.EtaleTest
