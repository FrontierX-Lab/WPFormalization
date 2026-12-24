import Mathlib.AlgebraicGeometry.Gluing

/-! The triple compatibility of actual open overlaps gives scheme gluing
data. The lift through the third overlap is the genuine open-immersion lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {J : Type u} (A : J → Scheme.{u}) (W : ∀ i, J → (A i).Opens)
  (t : ∀ i j, (W i j).toScheme ⟶ (W j i).toScheme)

private abbrev f (i j : J) := (W i j).ι
private abbrev triple (i j k : J) := pullback (f A W i j) (f A W i k)
private abbrev first (i j k : J) := pullback.fst (f A W i j) (f A W i k)
private abbrev second (i j k : J) := pullback.snd (f A W i j) (f A W i k)

variable (hR : ∀ i j k, Set.range (first A W i j k ≫ t i j ≫ f A W j i) ⊆
  Set.range (f A W j k))

/-- The transition into the third actual open overlap, when its image lies there. -/
def actualAtlasThirdOverlapMap (i j k : J) :
    triple A W i j k ⟶ (W j k).toScheme :=
  IsOpenImmersion.lift (f A W j k) (first A W i j k ≫ t i j ≫ f A W j i) (hR i j k)

@[reassoc (attr := simp)]
theorem actualAtlasThirdOverlapMap_ι (i j k : J) :
    actualAtlasThirdOverlapMap A W t hR i j k ≫ f A W j k =
      first A W i j k ≫ t i j ≫ f A W j i := IsOpenImmersion.lift_fac _ _ _

private def threeWay (i j k : J) : triple A W i j k ⟶ triple A W j k i :=
  pullback.lift (actualAtlasThirdOverlapMap A W t hR i j k)
    (first A W i j k ≫ t i j) (by simp)

@[reassoc (attr := simp)]
private theorem threeWay_first (i j k : J) :
    threeWay A W t hR i j k ≫ first A W j k i = actualAtlasThirdOverlapMap A W t hR i j k :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem threeWay_second (i j k : J) :
    threeWay A W t hR i j k ≫ second A W j k i = first A W i j k ≫ t i j :=
  pullback.lift_snd _ _ _

/-- An actual atlas with coherent open identifications glues as a scheme. -/
def actualOpenAtlasGlueData
    (hTop : ∀ i, W i i = ⊤)
    (hId : ∀ i, t i i = 𝟙 _)
    (hInv : ∀ i j, t i j ≫ t j i = 𝟙 _)
    (hComp : ∀ i j k, actualAtlasThirdOverlapMap A W t hR i j k ≫ t j k ≫ f A W k j =
      second A W i j k ≫ t i k ≫ f A W k i) :
    Scheme.GlueData where
  J := J
  U := A
  V ij := (W ij.1 ij.2).toScheme
  f i j := f A W i j
  f_id i := by
    change IsIso (W i i).ι
    rw [hTop i]
    exact (Scheme.topIso (A i)).isIso_hom
  f_open _ _ := inferInstance
  t := t
  t_id := hId
  t' := threeWay A W t hR
  t_fac := threeWay_second A W t hR
  cocycle i j k := by
    change threeWay A W t hR i j k ≫ threeWay A W t hR j k i ≫
      threeWay A W t hR k i j = 𝟙 (triple A W i j k)
    apply (cancel_mono (second A W i j k)).mp
    apply (cancel_mono (f A W i k)).mp
    simp only [Category.assoc, threeWay_second_assoc, threeWay_first_assoc, hComp,
      Category.id_comp]
    rw [← Category.assoc (t i j), hInv, Category.id_comp]
    exact pullback.condition

/-- Compatible chart structure maps give the actual structure morphism of
the glued scheme, with the prescribed restriction on every chart. -/
def actualGlueData_groundMap (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (p : ∀ i, D.U i ⟶ S)
    (h : ∀ i j, D.f i j ≫ p i = D.t i j ≫ D.f j i ≫ p j) : D.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact p
  rintro ⟨i, j⟩
  exact (h i j).trans (Category.assoc _ _ _).symm

@[reassoc (attr := simp)]
theorem actualGlueData_ι_groundMap (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (p : ∀ i, D.U i ⟶ S)
    (h : ∀ i j, D.f i j ≫ p i = D.t i j ≫ D.f j i ≫ p j) (i : D.J) :
    D.ι i ≫ actualGlueData_groundMap D p h = p i :=
  Multicoequalizer.π_desc _ _ _ _ _

end WP.AlgebraicGeometry.MarkedCurves
