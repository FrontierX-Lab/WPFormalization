import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y Z : Scheme.{0}} {n : ℕ}

/-- The ordered sections of the actual Cartesian pullback of a marked family. -/
def cartesianMarks (p : X ⟶ S) (f : T ⟶ S) (s : Fin n → (S ⟶ X))
    (hs : ∀ j, s j ≫ p = 𝟙 S) (j : Fin n) : T ⟶ pullback p f :=
  pullback.lift (f ≫ s j) (𝟙 T) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

@[reassoc, simp] theorem cartesianMarks_fst (p : X ⟶ S) (f : T ⟶ S) (s : Fin n → (S ⟶ X))
    (hs : ∀ j, s j ≫ p = 𝟙 S) (j : Fin n) :
    cartesianMarks p f s hs j ≫ pullback.fst p f = f ≫ s j := pullback.lift_fst _ _ _

@[reassoc, simp] theorem cartesianMarks_snd (p : X ⟶ S) (f : T ⟶ S) (s : Fin n → (S ⟶ X))
    (hs : ∀ j, s j ≫ p = 𝟙 S) (j : Fin n) :
    cartesianMarks p f s hs j ≫ pullback.snd p f = 𝟙 T := pullback.lift_snd _ _ _

private def mapMarkedPullbackHom {p : X ⟶ S} {q : Y ⟶ S} (f : T ⟶ S)
    (u : X ⟶ Y) (hu : u ≫ q = p) : pullback p f ⟶ pullback q f :=
  pullback.lift (pullback.fst p f ≫ u) (pullback.snd p f) (by
    rw [Category.assoc, hu, pullback.condition])

@[reassoc, simp] private theorem mapMarkedPullbackHom_fst {p : X ⟶ S} {q : Y ⟶ S} (f : T ⟶ S)
    (u : X ⟶ Y) (hu : u ≫ q = p) :
    mapMarkedPullbackHom f u hu ≫ pullback.fst q f = pullback.fst p f ≫ u :=
  pullback.lift_fst _ _ _

@[reassoc, simp] private theorem mapMarkedPullbackHom_snd {p : X ⟶ S} {q : Y ⟶ S} (f : T ⟶ S)
    (u : X ⟶ Y) (hu : u ≫ q = p) :
    mapMarkedPullbackHom f u hu ≫ pullback.snd q f = pullback.snd p f :=
  pullback.lift_snd _ _ _

namespace MarkedFamilyIso

variable {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
  {s : Fin n → (S ⟶ X)} {t : Fin n → (S ⟶ Y)} {v : Fin n → (S ⟶ Z)}

/-- Pullback of an actual isomorphism over the base with the same named
sections on both Cartesian objects. -/
protected def cartesian (a : MarkedFamilyIso p q s t) (f : T ⟶ S)
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S) :
    MarkedFamilyIso (pullback.snd p f) (pullback.snd q f)
      (cartesianMarks p f s hs) (cartesianMarks q f t ht) where
  iso :=
    { hom := mapMarkedPullbackHom f a.iso.hom a.hom_over
      inv := mapMarkedPullbackHom f a.iso.inv a.symm.hom_over
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, mapMarkedPullbackHom_fst f a.iso.inv a.symm.hom_over,
            ← Category.assoc, mapMarkedPullbackHom_fst f a.iso.hom a.hom_over,
            Category.assoc, a.iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, mapMarkedPullbackHom_snd f a.iso.inv a.symm.hom_over,
            mapMarkedPullbackHom_snd f a.iso.hom a.hom_over, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, mapMarkedPullbackHom_fst f a.iso.hom a.hom_over,
            ← Category.assoc, mapMarkedPullbackHom_fst f a.iso.inv a.symm.hom_over,
            Category.assoc, a.iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, mapMarkedPullbackHom_snd f a.iso.hom a.hom_over,
            mapMarkedPullbackHom_snd f a.iso.inv a.symm.hom_over, Category.id_comp] }
  hom_over := mapMarkedPullbackHom_snd f a.iso.hom a.hom_over
  marks i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, mapMarkedPullbackHom_fst, cartesianMarks_fst_assoc, a.marks, cartesianMarks_fst]
    · simp

@[reassoc, simp] theorem cartesian_hom_fst (a : MarkedFamilyIso p q s t) (f : T ⟶ S)
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S) :
    (a.cartesian f hs ht).iso.hom ≫ pullback.fst q f = pullback.fst p f ≫ a.iso.hom :=
  mapMarkedPullbackHom_fst f a.iso.hom a.hom_over

/-- The pullback map on marked morphisms preserves the original identity. -/
theorem cartesian_refl (f : T ⟶ S) (hs : ∀ i, s i ≫ p = 𝟙 S) :
    (MarkedFamilyIso.refl p s).cartesian f hs hs =
      MarkedFamilyIso.refl (pullback.snd p f) (cartesianMarks p f s hs) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext <;> simp [MarkedFamilyIso.refl, MarkedFamilyIso.cartesian]

/-- The pullback map preserves the original marked composition. -/
theorem cartesian_trans (a : MarkedFamilyIso p q s t) (b : MarkedFamilyIso q r t v)
    (f : T ⟶ S) (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S) (hv : ∀ i, v i ≫ r = 𝟙 S) :
    (a.trans b).cartesian f hs hv = (a.cartesian f hs ht).trans (b.cartesian f ht hv) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext <;> simp [MarkedFamilyIso.trans, MarkedFamilyIso.cartesian]

/-- The actual marked automorphism groups on two isomorphic marked objects
have the same underlying type by conjugation. -/
def automorphismEquiv (a : MarkedFamilyIso p q s t) : MarkedFamilyIso p p s s ≃ MarkedFamilyIso q q t t where
  toFun u := (a.symm.trans u).trans a
  invFun u := (a.trans u).trans a.symm
  left_inv u := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    simp [MarkedFamilyIso.trans, MarkedFamilyIso.symm]
  right_inv u := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    simp [MarkedFamilyIso.trans, MarkedFamilyIso.symm]

end MarkedFamilyIso

/-- The whole iterated marked Cartesian object compares to the direct base
change along the composite, with both real projections and section values. -/
def iteratedCartesianMarkedIso {U : Scheme.{0}} (p : X ⟶ S) (f : T ⟶ S) (g : U ⟶ T)
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S) :
    MarkedFamilyIso (pullback.snd (pullback.snd p f) g) (pullback.snd p (g ≫ f))
      (cartesianMarks (pullback.snd p f) g (cartesianMarks p f s hs) (cartesianMarks_snd p f s hs))
      (cartesianMarks p (g ≫ f) s hs) where
  iso := iteratedPullbackIso p f g
  hom_over := iteratedPullbackIso_snd _ _ _
  marks j := by
    apply pullback.hom_ext
    · rw [Category.assoc, iteratedPullbackIso_fst, cartesianMarks_fst_assoc,
        cartesianMarks_fst, cartesianMarks_fst, Category.assoc]
    · simp [Category.assoc, iteratedPullbackIso_snd]

/-- Stability of the actual geometrically marked curve fibre is preserved
under the literal iterated Cartesian pullback. Genus and the other family
properties belong to the independent prestable transport construction. -/
theorem cartesian_geometricAutomorphisms_finite {g : ℕ}
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) (K : Type) [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ T) :
    let p := F.prestable.projection
    let s := F.prestable.marks
    let t := cartesianMarks p f s F.prestable.section_eq
    let ss := cartesianMarks_snd p f s F.prestable.section_eq
    Finite (MarkedFamilyIso (pullback.snd (pullback.snd p f) y) (pullback.snd (pullback.snd p f) y)
      (cartesianMarks (pullback.snd p f) y t ss) (cartesianMarks (pullback.snd p f) y t ss)) := by
  intro p s t ss
  have hIso := iteratedCartesianMarkedIso p f y s F.prestable.section_eq
  haveI : Finite (MarkedFamilyIso (pullback.snd p (y ≫ f)) (pullback.snd p (y ≫ f))
      (cartesianMarks p (y ≫ f) s F.prestable.section_eq)
      (cartesianMarks p (y ≫ f) s F.prestable.section_eq)) := F.stable K (y ≫ f)
  exact Finite.of_injective hIso.automorphismEquiv hIso.automorphismEquiv.injective

end WP.AlgebraicGeometry.MarkedCurves
