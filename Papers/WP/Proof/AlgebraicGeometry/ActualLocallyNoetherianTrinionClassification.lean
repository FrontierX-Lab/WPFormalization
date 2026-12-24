import Papers.WP.Proof.AlgebraicGeometry.ActualLocallyNoetherianTrinionMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalRelativeTrinionFamily
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! Identification of the actual component-stable trinions with the
standard object over every locally Noetherian complex base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A component-stable trinion over a locally Noetherian base over a field
has a unique isomorphism to the actual relative line with its ordered marks. -/
@[instance_reducible] def actualLocallyNoetherianTrinionMarkedIso_unique {S : Scheme.{0}}
    [IsLocallyNoetherian S] (F : PointedRationalStableFamily S 3) (K : Type) [Field K]
    (y : S ⟶ Spec (CommRingCat.of K)) :
    Unique (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism K) y)
      F.prestable.marks (originalRelativeMark K y)) := by
  let e := (exists_actualTrinion_markedRelativeLineIso_of_locallyNoetherian F K y).some
  exact ⟨⟨e⟩, fun a => (originalRelativeMark_trivialization_subsingleton K y _ _).allEq a e⟩

/-- The full subcategory of the actual stable marked groupoid whose
geometric fibres satisfy the rational component criterion. -/
def componentStableTrinion (S : Scheme.{0}) : ObjectProperty (StableMarkedCurveFamily S 0 3) :=
  fun F => GeometricComponentStable F.prestable

/-- The canonical relative line belongs to the component-stable full
subcategory over every complex scheme. -/
def originalRelativeTrinionComponentStable {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of ℂ)) :
    (componentStableTrinion S).FullSubcategory :=
  ⟨originalRelativeTrinionStableFamily y,
    (originalRelativeTrinionRationalStableFamily y).componentStable⟩

/-- The original relative trinion is terminal among actual component-stable
trinions over a locally Noetherian complex scheme. -/
def originalRelativeTrinionComponentStable_isTerminal {S : Scheme.{0}} [IsLocallyNoetherian S]
    (y : S ⟶ Spec (CommRingCat.of ℂ)) :
    IsTerminal (originalRelativeTrinionComponentStable y) := by
  let key (F : (componentStableTrinion S).FullSubcategory) :=
    actualLocallyNoetherianTrinionMarkedIso_unique ⟨F.obj.prestable, F.property⟩ ℂ y
  apply IsTerminal.ofUniqueHom (fun F => ObjectProperty.homMk (key F).default)
  intro F a
  exact ObjectProperty.hom_ext (componentStableTrinion S) ((key F).uniq a.hom)

end WP.AlgebraicGeometry.MarkedCurves
