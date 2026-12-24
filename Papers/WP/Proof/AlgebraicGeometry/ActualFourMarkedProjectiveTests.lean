import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedGlobalPatchComparison
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! Closed diagonal in genus zero and the comparison property on arbitrary test schemes. -/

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
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis



theorem closed_diagonal {n : ℕ} {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F G : StableMarkedCurveFamily S 0 n) (hn : 3 ≤ n) :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsClosedImmersion Y.hom ∧ LocallyOfFinitePresentation Y.hom := by
  obtain ⟨Y, ⟨e⟩, _, hf, _, hl⟩ := exists_actualStableFiniteDiagonal F G p (by omega)
  exact ⟨Y, ⟨e⟩, (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨hf, actualStableGenusZero_representative_mono F G Y e⟩, hl⟩

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {S T Z : Scheme.{0}} {p : S ⟶ ground} {q : T ⟶ ground}
    {F : StableMarkedCurveFamily S 0 4} {G : StableMarkedCurveFamily T 0 4}
    {Y : Over (pullback p q)}
    (e : (actualStableChartComparison p q F G).obj.RepresentableBy Y)

local notation "L" => Y.hom ≫ pullback.fst p q
local notation "R" => Y.hom ≫ pullback.snd p q

include e in
theorem compare_ext (u v : Z ⟶ Y.left)
    (h : u ≫ L = v ≫ L) (k : u ≫ R = v ≫ R) : u = v := by
  have := chart_product_mono p q F G (by decide) e
  apply (cancel_mono Y.hom).mp
  apply pullback.hom_ext
  · rwa [Category.assoc, Category.assoc]
  · rwa [Category.assoc, Category.assoc]

include e in
theorem compare_read (u : Z ⟶ Y.left) :
    (u ≫ L) ≫ p = (u ≫ R) ≫ q ∧
    Nonempty (cartesianStableFamily F (u ≫ L) ⟶ cartesianStableFamily G (u ≫ R)) := by
  have h : (u ≫ L) ≫ p = (u ≫ R) ≫ q := by simp only [Category.assoc, pullback.condition]
  have ht : u ≫ Y.hom = pullback.lift _ _ h := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
    rw [pullback.lift_snd, Category.assoc]
  let d : Over.mk (pullback.lift _ _ h) ⟶ Y := Over.homMk u ht
  exact ⟨h, ⟨actualStableChartPointEquiv p q F G _ _ h (e.homEquiv d)⟩⟩

include e in
theorem compare_lift (y : Z ⟶ S) (z : Z ⟶ T) (h : y ≫ p = z ≫ q)
    (a : cartesianStableFamily F y ⟶ cartesianStableFamily G z) :
    ∃ u : Z ⟶ Y.left, u ≫ L = y ∧ u ≫ R = z := by
  let d : Over.mk (pullback.lift y z h) ⟶ Y :=
    (e.homEquiv (X := Over.mk (pullback.lift y z h))).symm
      ((actualStableChartPointEquiv p q F G y z h).symm a)
  exact ⟨d.left, by rw [← Category.assoc, Over.w]; exact pullback.lift_fst _ _ _,
    by rw [← Category.assoc, Over.w]; exact pullback.lift_snd _ _ _⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
