import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleMarkedConormal

/-! A genuine affine étale lifting preserves the whole marked cotangent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R]

private abbrev baseGround (T : Type) [CommRing T] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))

private abbrev markedMap {T : Type} [CommRing T] [Algebra R T] (ε : T →ₐ[R] R) :=
  Spec.map (CommRingCat.ofHom ε.toRingHom)

private theorem markedMap_over {T : Type} [CommRing T] [Algebra R T] (ε : T →ₐ[R] R) :
    markedMap ε ≫ baseGround T = 𝟙 (Spec (CommRingCat.of R)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext ε.commutes)

private theorem markedMap_closed {T : Type} [CommRing T] [Algebra R T] (ε : T →ₐ[R] R) :
    IsClosedImmersion (markedMap ε) :=
  IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap R T x, ε.commutes x⟩

private theorem pullbackBeta_isIso_congr {Y Y' E E' : Scheme.{0}}
    (s : Y ⟶ E) (t : Y' ⟶ E') {f f' : E' ⟶ E} {g g' : Y' ⟶ Y}
    (hf : f = f') (hg : g = g') (h : t ≫ f = g ≫ s) (h' : t ≫ f' = g' ≫ s) :
    IsIso ((Scheme.Modules.pullback t).map (beta s t f g h)) ↔
      IsIso ((Scheme.Modules.pullback t).map (beta s t f' g' h')) := by
  subst f'
  subst g'
  rfl

/-- The original cotangent and the cotangent of the original lifted
section agree as whole sheaves on the same affine coefficient scheme. -/
theorem actualAffineEtaleWholeMarkCotangent_map_isIso {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [IsNoetherianRing B]
    (ε : A →ₐ[R] R) (η : B →ₐ[R] R) (j : A →ₐ[R] B)
    (hj : j.toRingHom.Etale) (h : η.comp j = ε) :
    IsIso (conormalMap (markedMap ε) (markedMap η) (Spec.map (CommRingCat.ofHom j.toRingHom)) (𝟙 _)
      (actualAffineFlatSection_markSquare ε η j h)) := by
  obtain ⟨d, _, η', h', hRead, hConormal⟩ := actualAffineEtaleMarkedConormal_exists ε η j hj h
  let L := Localization.Away d
  let i := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let : IsOpenImmersion i := IsOpenImmersion.of_isLocalization d
  let : IsClosedImmersion (markedMap η) := markedMap_closed η
  let : IsClosedImmersion (markedMap η') := markedMap_closed η'
  have hi : i ≫ baseGround (R := R) B = baseGround (R := R) L := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x => (IsScalarTower.algebraMap_apply R B L x).symm)
  have he : markedMap η' ≫ i = markedMap η := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext hRead)
  have hm : markedMap η' ≫ i = 𝟙 (Spec (CommRingCat.of R)) ≫ markedMap η :=
    he.trans (Category.id_comp _).symm
  have hcart : IsPullback (markedMap η') (𝟙 _) i (markedMap η) :=
    sectionChart_isPullback (baseGround B) (markedMap η) (markedMap_over η)
      (baseGround L) (markedMap η') (markedMap_over η') (𝟙 _) i
      (hi.trans (Category.comp_id _).symm) hm
  let f := Spec.map (CommRingCat.ofHom j.toRingHom)
  let f' := Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom R B L).comp j).toRingHom)
  let s := markedMap ε
  let t := markedMap η
  let w := markedMap η'
  let h₁ := actualAffineFlatSection_markSquare ε η j h
  let h₂ := actualAffineFlatSection_markSquare ε η' _ h'
  let c := beta s t f (𝟙 _) h₁
  let c' := beta s w f' (𝟙 _) h₂
  let d' := beta t w i (𝟙 _) hm
  let : IsIso d' := openBeta_isIso _ _ _ _ hm hcart
  have h₁' : IsIso ((Scheme.Modules.pullback w).map c') := by
    change IsIso (conormalMap s w f' (𝟙 _) h₂) at hConormal
    unfold conormalMap at hConormal
    simpa only [isIso_comp_left_iff] using hConormal
  have hf : i ≫ f = f' := by simp [i, f, f', ← Spec.map_comp]; rfl
  have hc : IsIso ((Scheme.Modules.pullback w).map
      (beta s w (i ≫ f) (𝟙 _ ≫ 𝟙 _) (compositeSquare s t w f (𝟙 _) h₁ i (𝟙 _) hm))) :=
    (pullbackBeta_isIso_congr s w hf (Category.id_comp _) _ _).mpr h₁'
  rw [← beta_comp s t w f (𝟙 _) h₁ i (𝟙 _) hm] at hc
  simp only [Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] at hc
  have hmap : IsIso ((Scheme.Modules.pullback t).map c) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp w i ≪≫ Scheme.Modules.pullbackCongr he) c).mp hc
  change IsIso (conormalMap s t f (𝟙 _) h₁)
  unfold conormalMap
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
