import Papers.WP.Proof.AlgebraicGeometry.ActualValuedBubbleStable
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRegularMarks

/-! Adding one colliding mark by a rational tail modification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart WP.Geometry.Prestable

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp

variable [Algebra ℂ R] {g n : ℕ}
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)
    (a : Spec (CommRingCat.of R) ⟶ E.prestable.curve)
local notation "p" => E.prestable.projection
local notation "s" => E.prestable.marks
local notation "o" => IsLocalRing.closedPoint R

/-- A modified total space and the two distinguished lifts on its affine tail. -/
structure Collision where
  F : EtaleAxis (p) (s i)
  d : R
  nonzero : d ≠ 0
  D : Patch F.inc F.away.ι (F.projection d)
  w : Fin (n+1) → (B ⟶ D.src)
  old : ∀ j, w (Fin.castSucc j) ≫ D.down = s j
  last : w (Fin.last n) ≫ D.down = a
  chart : ∀ j, Nonempty (EtaleAxis (D.down ≫ p) (w j))
  zero : ∃ z, z ≫ F.tail d D = w i.castSucc ∧ z ≫ F.tailCoord d = value (0 : R)
  one : ∃ z, z ≫ F.tail d D = w (Fin.last n) ∧ z ≫ F.tailCoord d = value (1 : R)

namespace Collision

theorem make [IsLocalRing R] (ha : a ≫ p = 𝟙 _) (hne : a ≠ s i) (he : a o = s i o) :
    Nonempty (Collision E i a) := by
  obtain ⟨F⟩ := EtaleAxis.marked E i
  obtain ⟨b,d,hb,hd⟩ := F.collision ha he
  have hn : d ≠ 0 := by
    rintro rfl
    rw [F.unique_zero hd, F.fac] at hb
    exact hne hb.symm
  obtain ⟨D⟩ := F.make_patch d
  obtain ⟨v,hv,hv'⟩ := F.divisible_lift d D b 1 (by rw [mul_one,hd])
  obtain ⟨u,hu,hu'⟩ := F.divisible_lift d D F.lift 0 (by rw [mul_zero,F.zero])
  have extend (j : Fin n) :
      ∃ w : B ⟶ D.src, w ≫ D.down = s j ∧ Nonempty (EtaleAxis (D.down ≫ p) w) ∧
        (j = i → u ≫ F.tail d D = w) := by
    by_cases hj : j = i
    · subst j
      exact ⟨u ≫ F.tail d D, hu.trans F.fac,
        EtaleAxis.recenter _ _ (F.tail_base d D) rfl hu', fun _ => rfl⟩
    have hj' : s j o ≠ s i o := fun h =>
      Set.disjoint_left.mp (E.prestable.disjoint hj) ⟨o,h⟩ ⟨o,rfl⟩
    obtain ⟨w,hw,hw'⟩ := F.apart_lift d D _ (EtaleAxis.marked E j).some hj'
    exact ⟨w,hw,hw',fun h => (hj h).elim⟩
  choose w hw hw' hw₀ using extend
  refine ⟨⟨F,d,hn,D,Fin.snoc (α := fun _ => B ⟶ D.src) w (v ≫ F.tail d D),
    ?_, ?_, ?_, ⟨u,?_,hu'⟩, ⟨v,?_,hv'⟩⟩⟩
  · intro j
    rw [Fin.snoc_castSucc, hw]
  · rw [Fin.snoc_last,hv,hb]
  · intro j
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact EtaleAxis.recenter _ _ (F.tail_base d D) rfl hv'
    | cast j => rw [Fin.snoc_castSucc]; exact hw' j
  · rw [Fin.snoc_castSucc]; exact hw₀ i rfl
  rw [Fin.snoc_last]

end Collision

end WP.AlgebraicGeometry.MarkedCurves.SepTree
