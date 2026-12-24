import Papers.WP.Proof.AlgebraicGeometry.ActualStableRetainedGlobalEquivalence

/-! Universal curves over varying and possibly nonseparated locally Noetherian bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev T := retainPoint h
private abbrev Q := forgetPoint h

variable (Y : M g 0)

private abbrev P := universalPointFunctor h Y
private abbrev p := Y.family.prestable.projection

private theorem section_proj (X : M g 1) :
    ((T h).obj X).point ≫ ((forgetPoint h).obj X).family.prestable.projection =
      𝟙 ((forgetPoint h).obj X).base := ((T h).obj X).section_eq

/-- The projection of any retained test is the prescribed map to the base. -/
theorem retainedTest_projection (X : markedOverCurve h Y) :
    retainedTest h Y X ≫ p Y = X.hom.baseMap := by
  rw [retainedTest, Category.assoc]
  change ((T h).obj X.left).point ≫ X.hom.totalMap ≫ p Y = _
  rw [X.hom.square.w, ← Category.assoc, section_proj h X.left]
  exact Category.id_comp X.hom.baseMap

private theorem map_faithful {X Z : markedOverCurve h Y} (a b : X ⟶ Z)
    (hab : a.left.baseMap = b.left.baseMap) : a = b := by
  apply CostructuredArrow.hom_ext
  apply (retainPoint_map_bijective h (F := X.left) (G := Z.left)).1
  apply Subtype.ext
  exact (lift_unique X.hom Z.hom b.left.baseMap
    (congrArg Arrow.baseMap (CostructuredArrow.w b))).unique
      ⟨hab,CostructuredArrow.w a⟩ ⟨rfl,CostructuredArrow.w b⟩

private theorem map_full {X Z : markedOverCurve h Y} (u : X.left.base ⟶ Z.left.base)
    (hu : u ≫ retainedTest h Y Z = retainedTest h Y X) : ∃ a : X ⟶ Z, a.left.baseMap = u := by
  have hv : u ≫ Z.hom.baseMap = X.hom.baseMap := by
    rw [← retainedTest_projection, ← Category.assoc, hu, retainedTest_projection]
  obtain ⟨k, ⟨hk,he⟩, _⟩ := lift_unique X.hom Z.hom u hv
  have hm : ((T h).obj X.left).point ≫ k.totalMap =
      k.baseMap ≫ ((T h).obj Z.left).point := by
    apply Z.hom.square.hom_ext
    · have hq : k.totalMap ≫ Z.hom.totalMap = X.hom.totalMap := congrArg Arrow.totalMap he
      rw [Category.assoc, hq, Category.assoc, hk]
      exact hu.symm
    · rw [Category.assoc, k.square.w, ← Category.assoc, section_proj h X.left,
        Category.assoc k.baseMap, section_proj h Z.left]
      exact (Category.id_comp k.baseMap).trans (Category.comp_id k.baseMap).symm
  obtain ⟨b,hb⟩ := (retainPoint_map_bijective h (F := X.left) (G := Z.left)).2 ⟨k,hm⟩
  have e : (Q h).map b = k := congrArg Subtype.val hb
  exact ⟨CostructuredArrow.homMk b ((congrArg (· ≫ Z.hom) e).trans he),
    (congrArg Arrow.baseMap e).trans hk⟩

/-- The graph of a test of the curve, including tests meeting singular fibres. -/
def universalTestGraph {B : Scheme.{0}} [IsLocallyNoetherian B]
    (u : B ⟶ Y.family.prestable.curve) : W g where
  family := Y.pull (u ≫ p Y)
  point := pullback.lift u (𝟙 B) (Category.id_comp (u ≫ p Y)).symm
  section_eq := pullback.lift_snd _ _ _

set_option maxRecDepth 5800 in
-- The recovery map lies over the identity of the actual graph's base.
/-- Gluing the expansions of the graph over affine opens realizes every test,
even if the given unmarked family is over a nonseparated test scheme. -/
theorem universalPointFunctor_essSurj_all : (P h Y).EssSurj := by
  constructor
  intro t
  let _ : IsLocallyNoetherian t.obj.left := t.property
  let u := t.obj.hom
  let X := universalTestGraph Y u
  obtain ⟨e,he⟩ := retainedExpansion_recovery h X
  let Z : markedOverCurve h Y := CostructuredArrow.mk (e.hom.val ≫ Y.pullMap (u ≫ p Y))
  have hp : ((T h).obj (retainedExpansion h X)).point ≫ e.hom.val.totalMap = X.point := by
    exact e.hom.property.trans ((congrArg (· ≫ X.point) he).trans (Category.id_comp _))
  have ht : retainedTest h Y Z = u := by
    change ((T h).obj (retainedExpansion h X)).point ≫ e.hom.val.totalMap ≫
      pullback.fst (p Y) (u ≫ p Y) = u
    rw [← Category.assoc, hp]
    exact pullback.lift_fst _ _ _
  refine ⟨Z, ⟨(universalPointTests Y).isoMk (Over.isoMk (Iso.refl t.obj.left) ?_)⟩⟩
  exact (Category.id_comp u).trans ht.symm

/-- For any fixed family, its actual total curve represents the marked fibre of
stabilization on all locally Noetherian tests. -/
theorem universalPointFunctor_isEquivalence_all : (universalPointFunctor h Y).IsEquivalence where
  faithful := ⟨fun {X Z} {a b} e => map_faithful h Y a b (congrArg (fun k => k.hom.left) e)⟩
  full := by
    constructor
    intro X Z a
    obtain ⟨b,hb⟩ := map_full h Y (X := X) (Z := Z) a.hom.left (Over.w a.hom)
    exact ⟨b,ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ hb)⟩
  essSurj := universalPointFunctor_essSurj_all h Y

/-- The representing equivalence has the original retained-point functor as its forward map. -/
def universalPointEquivalenceAll :
    markedOverCurve h Y ≌ (universalPointTests Y).FullSubcategory :=
  letI := universalPointFunctor_isEquivalence_all h Y
  (universalPointFunctor h Y).asEquivalence

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
