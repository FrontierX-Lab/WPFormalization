import Papers.WP.Proof.AlgebraicGeometry.ActualStableUniversalAllTests
import Mathlib.CategoryTheory.Adjunction.Basic

/-! A relative representative for stabilization, functorial on all Cartesian arrows. -/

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

private abbrev p := Y.family.prestable.projection
private abbrev P := universalPointFunctor h Y
private abbrev X := diagonalSection Y

private instance : IsLocallyNoetherian Y.family.prestable.curve := (X Y).family.noetherian

/-- A one-marked family based on the entire curve, with its stabilization map to Y. -/
def forgetPointRepresentative : markedOverCurve h Y :=
  CostructuredArrow.mk ((retainedExpansion_recovery h (X Y)).choose.hom.val ≫ Y.pullMap (p Y))

private abbrev D := forgetPointRepresentative h Y

/-- The representative is based on the literal total curve. -/
theorem forgetPointRepresentative_projection :
    (D h Y).hom.baseMap = Y.family.prestable.projection := by
  let e := (retainedExpansion_recovery h (X Y)).choose
  have he : e.hom.val.baseMap = 𝟙 (X Y).family.base :=
    (retainedExpansion_recovery h (X Y)).choose_spec
  change e.hom.val.baseMap ≫ p Y = p Y
  rw [he]
  exact Category.id_comp (p Y)

/-- The retained marking of the representative is the identity test of the total curve. -/
theorem forgetPointRepresentative_test :
    retainedTest h Y (D h Y) = 𝟙 Y.family.prestable.curve := by
  let e := (retainedExpansion_recovery h (X Y)).choose
  have he : e.hom.val.baseMap = 𝟙 (X Y).family.base :=
    (retainedExpansion_recovery h (X Y)).choose_spec
  have hp : ((T h).obj (retainedExpansion h (X Y))).point ≫ e.hom.val.totalMap = (X Y).point :=
    e.hom.property.trans ((congrArg (· ≫ (X Y).point) he).trans (Category.id_comp _))
  change ((T h).obj (retainedExpansion h (X Y))).point ≫ e.hom.val.totalMap ≫
    pullback.fst (p Y) (p Y) = _
  rw [← Category.assoc, hp]
  exact pullback.diagonal_fst _

theorem forgetPointRepresentative_base {Z : markedOverCurve h Y} (a : Z ⟶ D h Y) :
    a.left.baseMap = retainedTest h Y Z := by
  have e := retainedTest_naturality h Y a
  rw [forgetPointRepresentative_test] at e
  exact (Category.comp_id a.left.baseMap).symm.trans e

/-- The relative representative is terminal in the full category of marked lifts
of Y. Every such lift is obtained by a unique Cartesian arrow. -/
def forgetPointRepresentative_terminal : IsTerminal (D h Y) := by
  let _ := universalPointFunctor_isEquivalence_all h Y
  let existsMap (Z : markedOverCurve h Y) : Z ⟶ D h Y := by
    have he : retainedTest h Y Z ≫ retainedTest h Y (D h Y) = retainedTest h Y Z := by
      rw [forgetPointRepresentative_test]
      exact Category.comp_id _
    exact (P h Y).preimage (ObjectProperty.homMk (Over.homMk (retainedTest h Y Z) he))
  refine IsTerminal.ofUniqueHom existsMap (fun Z a => ?_)
  apply (P h Y).map_injective
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  exact (forgetPointRepresentative_base h Y a).trans
    (forgetPointRepresentative_base h Y (existsMap Z)).symm

private abbrev obj := (D h Y).left

/-- The natural bijection between lifts with fixed source and arrows to the representative. -/
def forgetPointHomEquiv (F : M g 1) : ((Q h).obj F ⟶ Y) ≃ (F ⟶ obj h Y) where
  toFun a := ((forgetPointRepresentative_terminal h Y).from (CostructuredArrow.mk a)).left
  invFun u := (Q h).map u ≫ (D h Y).hom
  left_inv a := CostructuredArrow.w
    ((forgetPointRepresentative_terminal h Y).from (CostructuredArrow.mk a))
  right_inv u := by
    let Z : markedOverCurve h Y := CostructuredArrow.mk ((Q h).map u ≫ (D h Y).hom)
    let a : Z ⟶ D h Y := CostructuredArrow.homMk u rfl
    exact congrArg (fun k : Z ⟶ D h Y => k.left)
      ((forgetPointRepresentative_terminal h Y).hom_ext _ a)

theorem forgetPointHomEquiv_base (F : M g 1) (a : (Q h).obj F ⟶ Y) :
    (forgetPointHomEquiv h Y F a).baseMap = (forgetImage h).app F ≫ a.totalMap :=
  forgetPointRepresentative_base h Y
    ((forgetPointRepresentative_terminal h Y).from (CostructuredArrow.mk a))

private theorem natural (A B : M g 1) (Y : M g 0) (u : A ⟶ B) (a : (Q h).obj B ⟶ Y) :
    forgetPointHomEquiv h Y A ((Q h).map u ≫ a) = u ≫ forgetPointHomEquiv h Y B a := by
  apply (forgetPointHomEquiv h Y A).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (Q h).map (u ≫ _) ≫ (D h Y).hom
  rw [Functor.map_comp, Category.assoc]
  exact congrArg ((Q h).map u ≫ ·) ((forgetPointHomEquiv h Y B).symm_apply_apply a).symm

/-- Expansion of the tautological point is functorial, including on nonflat base changes. -/
def forgetPointRepresentativeFunctor : M g 0 ⥤ M g 1 :=
  Adjunction.rightAdjointOfEquiv (F := Q h) (G_obj := obj h)
    (fun F Y => forgetPointHomEquiv h Y F) (natural h)

/-- The universal curve gives a right adjoint on total categories. -/
def forgetPointAdjunction : forgetPoint h ⊣ forgetPointRepresentativeFunctor h :=
  Adjunction.adjunctionOfEquivRight (F := Q h) (G_obj := obj h)
    (fun F Y => forgetPointHomEquiv h Y F) (natural h)

theorem forgetPointRepresentativeFunctor_base {Y Z : M g 0} (a : Y ⟶ Z) :
    ((forgetPointRepresentativeFunctor h).map a).baseMap = a.totalMap := by
  change (forgetPointHomEquiv h Z (obj h Y)
    (((Q h).map (𝟙 _) ≫ (D h Y).hom) ≫ a)).baseMap = _
  rw [(Q h).map_id,Category.id_comp,forgetPointHomEquiv_base]
  change (forgetImage h).app (obj h Y) ≫ (D h Y).hom.totalMap ≫ a.totalMap = _
  rw [← Category.assoc]
  change retainedTest h Y (D h Y) ≫ a.totalMap = _
  rw [forgetPointRepresentative_test]
  exact Category.id_comp _

/-- Relative representatives commute with arbitrary changes of base by pullback. -/
theorem forgetPointRepresentative_isPullback {Y Z : M g 0} (a : Y ⟶ Z) :
    IsPullback ((forgetPointRepresentativeFunctor h).map a).baseMap (D h Y).hom.baseMap
      (D h Z).hom.baseMap a.baseMap := by
  rw [forgetPointRepresentativeFunctor_base, forgetPointRepresentative_projection,
    forgetPointRepresentative_projection]
  exact a.square

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
