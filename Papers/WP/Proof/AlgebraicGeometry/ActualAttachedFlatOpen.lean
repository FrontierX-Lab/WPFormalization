import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFlatSplitting

/-! Flat sections on invariant open rectangles and on the complements of the branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ S}

variable [IsAffine S] [IsClosedImmersion i] [IsClosedImmersion j]

private theorem appFlat (r : Z ⟶ S) (i : X ⟶ Z) [IsClosedImmersion i]
    [Flat (i ≫ r)] (U : Z.affineOpens) :
    ((i.app U).hom.comp (r.appLE ⊤ U (by simp)).hom).Flat := by
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (i ≫ r).flat_appLE (isAffineOpen_top _) (U.2.preimage i) _

omit [IsAffine S] [IsClosedImmersion i] in
private theorem appRetraction (i : X ⟶ Z) (f : Z ⟶ X) (hi : i ≫ f = 𝟙 _)
    (U : Z.Opens) (hf : U ≤ f ⁻¹ᵁ (i ⁻¹ᵁ U)) :
    (i.app U).hom.comp (f.appLE (i ⁻¹ᵁ U) U hf).hom = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [hi]
  exact congrArg CommRingCat.Hom.hom ((Scheme.Hom.appLE_eq_app (𝟙 X)).trans (Scheme.Hom.id_app _))

omit [IsAffine S] [IsClosedImmersion i] in
private theorem appOver (r : Z ⟶ S) (i : X ⟶ Z) (f : Z ⟶ X) (hi : f ≫ i ≫ r = r)
    (U : Z.Opens) (hf : U ≤ f ⁻¹ᵁ (i ⁻¹ᵁ U)) :
    (f.appLE (i ⁻¹ᵁ U) U hf).hom.comp
      ((i.app U).hom.comp (r.appLE ⊤ U (by simp)).hom) = (r.appLE ⊤ U (by simp)).hom := by
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, hi]

theorem pair_app [Flat (i ≫ r)] [Flat (j ≫ r)]
    (h : i.ker ⊓ j.ker = ⊥) (f : Z ⟶ X) (g : Z ⟶ Y)
    (hi : i ≫ f = 𝟙 _) (hj : j ≫ g = 𝟙 _) (hp : f ≫ i ≫ r = r) (hq : g ≫ j ≫ r = r)
    (e : i ≫ g ≫ j ≫ f ≫ i = i ≫ g ≫ j)
    (U : Z.affineOpens) (hf : (U : Z.Opens) ≤ f ⁻¹ᵁ (i ⁻¹ᵁ U))
    (hg : (U : Z.Opens) ≤ g ⁻¹ᵁ (j ⁻¹ᵁ U)) :
    (r.appLE ⊤ U (by simp)).hom.Flat := by
  apply pair_split _ _ _ _ _ (appFlat r i U) (appFlat r j U)
    (joint_zero h U) (appOver r i f hp _ hf) (appOver r j g hq _ hg)
    (appRetraction i f hi _ hf) (appRetraction j g hj _ hg)
  intro x
  change i.app U ((g.appLE _ _ hg) (j.app U x)) =
    i.app U ((g.appLE _ _ hg) (j.app U ((f.appLE _ _ hf) (i.app U x))))
  simp only [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE,
    ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  simp only [Category.assoc, e]

theorem single_app [Flat (i ≫ r)] (h : i.ker ⊓ j.ker = ⊥)
    (U : Z.affineOpens) (he : j ⁻¹ᵁ (U : Z.Opens) = ⊥) :
    (r.appLE ⊤ U (by simp)).hom.Flat := by
  apply single_split _ _ (appFlat r i U) (i.app_surjective U U.2)
  intro x hx
  apply joint_zero h U x hx
  apply Y.IsSheaf.section_ext
  intro y hy
  rw [he] at hy
  exact False.elim hy

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
