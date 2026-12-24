import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedUniversalSquare

/-! Cartesian families over locally Noetherian complex tests of the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ



open StableMarkedFamilyOver
private abbrev M := StableMarkedFamilyOver (Spec (CommRingCat.of ℂ)) 0 4

def universal : M where
  base := projectiveLine ℂ
  noetherian := by
    let _ : IsProper axis := ProjectiveLineRigidity.lineStructure_proper ℂ
    exact LocallyOfFiniteType.isLocallyNoetherian axis
  ground := axis
  family := model

def classifyingArrow (F : M) : F ⟶ universal where
  baseMap := classify F.ground F.family
  totalMap := classifyCurve F.ground F.family
  ground_eq := classify_ground F.ground F.family
  square := (classify_cartesian F.ground F.family).1
  marks := (classify_cartesian F.ground F.family).2

def universal_terminal : IsTerminal universal := by
  refine IsTerminal.ofUniqueHom classifyingArrow ?_
  intro F b
  have h := classify_unique F.ground F.family b.baseMap b.totalMap b.ground_eq b.square b.marks
  exact Arrow.ext h.1 h.2

def projectiveTests : ObjectProperty (Over (projectiveLine ℂ)) :=
  fun t => IsLocallyNoetherian t.left

theorem arrow_naturality {F G : M} (a : F ⟶ G) :
    a ≫ classifyingArrow G = classifyingArrow F := universal_terminal.hom_ext _ _

def testFunctor : M ⥤ projectiveTests.FullSubcategory where
  obj F := ⟨Over.mk (classify F.ground F.family), F.noetherian⟩
  map a := ObjectProperty.homMk (Over.homMk a.baseMap
    (congrArg Arrow.baseMap (arrow_naturality a)))
  map_id _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ rfl)

theorem testFunctor_isEquivalence : testFunctor.IsEquivalence where
  faithful := by
    constructor
    intro F G a b he
    have h : a.baseMap = b.baseMap := congrArg (fun f => f.hom.left) he
    have ha := arrow_naturality a
    exact (lift_unique (classifyingArrow F) (classifyingArrow G) a.baseMap
      (congrArg Arrow.baseMap ha)).unique ⟨rfl,ha⟩ ⟨h.symm,arrow_naturality b⟩
  full := by
    constructor
    intro F G f
    obtain ⟨a,⟨ha,_⟩,_⟩ := lift_unique (classifyingArrow F) (classifyingArrow G)
      f.hom.left (Over.w f.hom)
    exact ⟨a,ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ha)⟩
  essSurj := by
    constructor
    intro t
    let _ : IsLocallyNoetherian t.obj.left := t.property
    let a := universal.pullMap t.obj.hom
    have h := universal_terminal.hom_ext a (classifyingArrow _)
    refine ⟨universal.pull t.obj.hom,⟨projectiveTests.isoMk (Over.isoMk
      (Iso.refl t.obj.left) ?_)⟩⟩
    exact (Category.id_comp _).trans (congrArg Arrow.baseMap h)

/-- The equivalence keeps the original test scheme and the original map of bases. -/
def projectiveEquivalence : M ≌ projectiveTests.FullSubcategory :=
  let _ := testFunctor_isEquivalence
  testFunctor.asEquivalence

end WP.AlgebraicGeometry.MarkedCurves.FourChart
