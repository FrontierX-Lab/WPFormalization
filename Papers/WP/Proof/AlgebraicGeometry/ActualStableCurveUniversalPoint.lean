import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveExpansionTarget
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! Fix an actual unmarked family. A marked family with a Cartesian arrow
from its stabilization to the fixed family defines a point on its total curve.
Expansion of the diagonal realizes every locally Noetherian test of that curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n
private abbrev W (g : ℕ) := StableCurveWithSection U g

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0)

/-- The locally Noetherian tests of the actual total curve of the fixed family. -/
def universalPointTests : ObjectProperty (Over Y.family.prestable.curve) :=
  fun t => IsLocallyNoetherian t.left

/-- An object consists of a one-marked family and a Cartesian comparison
of its stabilization to the fixed unmarked family. -/
abbrev markedOverCurve := CostructuredArrow (forgetPoint h) Y

/-- The literal image of the given mark in the fixed curve. -/
def retainedTest (Z : markedOverCurve h Y) : Z.left.base ⟶ Y.family.prestable.curve :=
  (forgetImage h).app Z.left ≫ Z.hom.totalMap

theorem retainedTest_naturality {Z Z' : markedOverCurve h Y} (f : Z ⟶ Z') :
    f.left.baseMap ≫ retainedTest h Y Z' = retainedTest h Y Z := by
  have hf : ((forgetPoint h).map f.left).totalMap ≫ Z'.hom.totalMap = Z.hom.totalMap :=
    congrArg Arrow.totalMap (CostructuredArrow.w f)
  have hn : f.left.baseMap ≫ (forgetImage h).app Z'.left =
      (forgetImage h).app Z.left ≫ ((forgetPoint h).map f.left).totalMap :=
    (forgetImage h).naturality f.left
  rw [retainedTest, retainedTest, ← Category.assoc, hn, Category.assoc, hf]

/-- The candidate universal-curve functor on the entire marked fibre. -/
def universalPointFunctor : markedOverCurve h Y ⥤ (universalPointTests Y).FullSubcategory where
  obj Z := ⟨Over.mk (retainedTest h Y Z), Z.left.noetherian⟩
  map f := ObjectProperty.homMk (Over.homMk f.left.baseMap (retainedTest_naturality h Y f))
  map_id _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ rfl)

private abbrev p := Y.family.prestable.projection

local instance curveProper : IsProper (p Y) := Y.family.prestable.proper
local instance curveNoeth : IsLocallyNoetherian Y.family.prestable.curve :=
  LocallyOfFiniteType.isLocallyNoetherian (p Y)

/-- The tautological diagonal point, viewed on the ordinary pullback family. -/
def diagonalSection : W g where
  family := Y.pull (p Y)
  point := pullback.diagonal (p Y)
  section_eq := pullback.diagonal_snd _

variable [Y.base.IsSeparated]

local instance diagonalSeparated : (diagonalSection Y).family.base.IsSeparated := by
  change Y.family.prestable.curve.IsSeparated
  constructor
  have h : IsSeparated (p Y ≫ terminal.from Y.base) := inferInstance
  rwa [terminal.comp_from] at h

/-- The actual stable one-marked expansion over the total curve, equipped
with the canonical comparison from its stabilization back to the fixed family. -/
def diagonalExpansion : markedOverCurve h Y :=
  CostructuredArrow.mk (((diagonalSection Y).recoverSection h).hom.val ≫ Y.pullMap (p Y))

theorem diagonalExpansion_test :
    retainedTest h Y (diagonalExpansion h Y) = 𝟙 Y.family.prestable.curve := by
  let X := diagonalSection Y
  let b := (X.recoverSection h).hom
  have he : (forgetImage h).app X.expandSection ≫ b.val.totalMap = X.point := by
    exact b.property.trans (Category.id_comp X.point)
  change ((forgetImage h).app X.expandSection ≫ b.val.totalMap ≫ pullback.fst (p Y) (p Y)) = _
  rw [← Category.assoc, he]
  exact pullback.diagonal_fst _

/-- The full subcategory of marked families obtained by Cartesian arrows to
the expanded diagonal, without specifying a choice of such an arrow. -/
def diagonalExpansionImage : ObjectProperty (markedOverCurve h Y) :=
  fun Z => Nonempty (Z ⟶ diagonalExpansion h Y)

/-- Every comparison to the expanded diagonal has prescribed base map. -/
theorem diagonalExpansion_base {Z : markedOverCurve h Y} (a : Z ⟶ diagonalExpansion h Y) :
    a.left.baseMap = retainedTest h Y Z := by
  have e := retainedTest_naturality h Y a
  rw [diagonalExpansion_test] at e
  exact (Category.comp_id a.left.baseMap).symm.trans e

/-- Every test of the original total curve has a marked lift with the
same test map. This works at nodes, including over nonreduced test schemes. -/
theorem exists_diagonalExpansion_lift (t : (universalPointTests Y).FullSubcategory) :
    ∃ Z : markedOverCurve h Y, diagonalExpansionImage h Y Z ∧
      Nonempty ((universalPointFunctor h Y).obj Z ≅ t) := by
  let D := diagonalExpansion h Y
  let _ : IsLocallyNoetherian t.obj.left := t.property
  let k := D.left.pullMap t.obj.hom
  let Z : markedOverCurve h Y := CostructuredArrow.mk ((forgetPoint h).map k ≫ D.hom)
  let a : Z ⟶ D := CostructuredArrow.homMk k rfl
  have he : t.obj.hom = retainedTest h Y Z := diagonalExpansion_base h Y a
  refine ⟨Z, ⟨a⟩, ⟨(universalPointTests Y).isoMk (Over.isoMk (Iso.refl t.obj.left) ?_)⟩⟩
  exact (Category.id_comp t.obj.hom).trans he

/-- Retaining the image of the mark is essentially surjective on the
whole fibre over the fixed unmarked family. -/
theorem universalPointFunctor_essSurj : (universalPointFunctor h Y).EssSurj := by
  constructor
  intro t
  obtain ⟨Z, _, e⟩ := exists_diagonalExpansion_lift h Y t
  exact ⟨Z, e⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
