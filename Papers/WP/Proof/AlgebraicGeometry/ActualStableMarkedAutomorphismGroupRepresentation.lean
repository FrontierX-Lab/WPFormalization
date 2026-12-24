import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! The relative group object carried by an actual marked self-isomorphism representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev selfIsoPresheaf := (actualStableMarkedIsomorphismZariskiSheaf F F).obj

private abbrev cartesianEnd (U : (Over S)ᵒᵖ) := End (cartesianStableFamily F U.unop.hom)

private def markedAutomorphismPullback {U V : (Over S)ᵒᵖ} (f : U ⟶ V) :
    cartesianEnd F U →* cartesianEnd F V where
  toFun := (selfIsoPresheaf F).map f
  map_one' := by
    simp only [End.one_def]
    change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := stableMarkedFamilyPseudofunctor g n) (M₁ := F) (M₂ := F)
      (𝟙 _) f.unop.left V.unop.hom V.unop.hom =
      𝟙 (((stableMarkedFamilyPseudofunctor g n).map V.unop.hom.op.toLoc).toFunctor.obj F)
    simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ← Cat.Hom₂.comp_app]
  map_mul' a b := by
    simp only [End.mul_def]
    change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := stableMarkedFamilyPseudofunctor g n) (b ≫ a)
        f.unop.left V.unop.hom V.unop.hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := stableMarkedFamilyPseudofunctor g n) b f.unop.left V.unop.hom V.unop.hom ≫
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := stableMarkedFamilyPseudofunctor g n) a f.unop.left V.unop.hom V.unop.hom
    simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Category.assoc,
      ← reassoc_of% Cat.Hom₂.comp_app]

private def groupValuedLift {C : Type*} [Category C] (P : C ⥤ Type)
    [∀ U, Group (P.obj U)] (m : ∀ {U V}, (U ⟶ V) → (P.obj U →* P.obj V))
    (hm : ∀ {U V} (f : U ⟶ V) (a : P.obj U), m f a = P.map f a) : C ⥤ GrpCat where
  obj U := GrpCat.of (P.obj U)
  map f := GrpCat.ofHom (m f)
  map_id U := by
    refine GrpCat.ext fun a ↦ ?_
    change m (𝟙 U) a = a
    rw [hm]
    exact ConcreteCategory.congr_hom (P.map_id U) a
  map_comp f k := by
    refine GrpCat.ext fun a ↦ ?_
    change m (f ≫ k) a = m k (m f a)
    simp only [hm]
    exact ConcreteCategory.congr_hom (P.map_comp f k) a

/-- Endomorphisms in the original marked groupoid, with the same Cartesian
restriction as the original isomorphism sheaf, form a presheaf of groups. -/
def actualStableMarkedAutomorphismGroupPresheaf (F : StableMarkedCurveFamily S g n) :
    (Over S)ᵒᵖ ⥤ GrpCat.{0} := by
  letI : ∀ U, Group ((selfIsoPresheaf F).obj U) :=
    fun U ↦ inferInstanceAs (Group (cartesianEnd F U))
  exact groupValuedLift (selfIsoPresheaf F) (fun {_ _} f ↦ markedAutomorphismPullback F f)
    (fun {_ _} _ _ ↦ rfl)

/-- Forgetting the group operations returns precisely the original relative
presheaf of marked self-isomorphisms on all base-change tests. -/
def actualStableMarkedAutomorphismGroupPresheaf_forget :
    actualStableMarkedAutomorphismGroupPresheaf F ⋙ forget GrpCat ≅ selfIsoPresheaf F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- Any scheme representing the genuine marked self-isomorphisms acquires the
relative group object induced by composition of those original isomorphisms. -/
@[instance_reducible]
def actualStableMarkedAutomorphismRepresentative_group (Y : Over S)
    (E : (selfIsoPresheaf F).RepresentableBy Y) : GrpObj (Over.mk Y.hom) := by
  let j : Over.mk Y.hom ≅ Y := Over.isoMk (Iso.refl _) (Category.id_comp _)
  exact GrpObj.ofRepresentableBy _ (actualStableMarkedAutomorphismGroupPresheaf F)
    ((E.ofIsoObj j).ofIso (actualStableMarkedAutomorphismGroupPresheaf_forget F).symm)

/-- Evaluation of the original self-isomorphism representative at a geometric
point gives the actual automorphisms of the original ordered fibre. -/
def actualStableMarkedAutomorphismRepresentative_geometricPoints (Y : Over S)
    (E : (selfIsoPresheaf F).RepresentableBy Y)
    (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S) :
    {v : Spec (CommRingCat.of L) ⟶ Y.left // v ≫ Y.hom = y} ≃
      MarkedFamilyIso (Limits.pullback.snd F.prestable.projection y)
        (Limits.pullback.snd F.prestable.projection y)
        (fibreMarks F.prestable y) (fibreMarks F.prestable y) := by
  let e : {v : Spec (CommRingCat.of L) ⟶ Y.left // v ≫ Y.hom = y} ≃
      (Over.mk y ⟶ Y) :=
    { toFun := fun v ↦ Over.homMk v.1 v.2
      invFun := fun v ↦ ⟨v.left, Over.w v⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Over.OverMorphism.ext rfl }
  exact e.trans E.homEquiv

end WP.AlgebraicGeometry.MarkedCurves
