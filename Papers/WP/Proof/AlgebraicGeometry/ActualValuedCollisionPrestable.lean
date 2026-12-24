import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCollisionModification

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
    {E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n} {i : Fin n}
    {a : Spec (CommRingCat.of R) ⟶ E.prestable.curve}
local notation "p" => E.prestable.projection
local notation "s" => E.prestable.marks
local notation "o" => IsLocalRing.closedPoint R

namespace Collision

variable (L : Collision E i a)

local notation "q" => L.D.down ≫ p

theorem section_eq (j : Fin (n + 1)) : L.w j ≫ q = 𝟙 _ := (L.chart j).some.section_eq

theorem fibre (u : k ⟶ B) : PrestableFieldFibre (pullback.snd (q) u) g :=
  L.F.fibre L.d L.D E.prestable.geometricFibres
    (fun _ _ z => (cartesianPrestableFamily E.prestable z).smoothMarks i) u

theorem connected : GeometricallyConnected (q) := by
  constructor
  intro M _ u Z b c h
  let : Nonempty ↥(pullback (q) u) :=
    ⟨sectionOver u _ (L.section_eq (Fin.last n)) (IsLocalRing.closedPoint M)⟩
  have := actualFieldScheme_connected_of_groundConstants_surjective _
    (L.fibre u).constants.surjective
  exact h.isoPullback.hom.homeomorph.connectedSpace_iff.mpr this

variable [IsDomain R] [ValuationRing R]

theorem separated : L.w i.castSucc o ≠ L.w (Fin.last n) o := by
  obtain ⟨u,hu,hu'⟩ := L.zero
  obtain ⟨v,hv,hv'⟩ := L.one
  intro h
  rw [← hu,← hv,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at h
  have he := congrArg (L.F.tailCoord L.d) ((L.F.tail L.d L.D).isOpenEmbedding.injective h)
  change (u ≫ L.F.tailCoord L.d) o = (v ≫ L.F.tailCoord L.d) o at he
  rw [hu',hv'] at he
  exact value_apart _ _ (by simp) _ _ he

theorem distinct (he : a o = s i o) : Function.Injective (fun j => L.w j o) := by
  have split (j : Fin n) : L.w j.castSucc o ≠ L.w (Fin.last n) o := by
    intro h
    have h' := congrArg L.D.down h
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply, L.old,L.last,he] at h'
    by_cases hj : j = i
    · subst j
      exact L.separated h
    exact Set.disjoint_left.mp (E.prestable.disjoint hj) ⟨o,h'⟩ ⟨o,rfl⟩
  intro j l h
  cases j using Fin.lastCases <;> cases l using Fin.lastCases
  · rfl
  · exact (split _ h.symm).elim
  · exact (split _ h).elim
  rename_i j l
  have h' := congrArg L.D.down h
  change L.D.down (L.w j.castSucc o) = L.D.down (L.w l.castSucc o) at h'
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, L.old, L.old] at h'
  by_cases hj : j = l
  · exact congrArg Fin.castSucc hj
  exact (Set.disjoint_left.mp (E.prestable.disjoint hj) ⟨o,h'⟩ ⟨o,rfl⟩).elim

/-- The modified model with all the old sections and its one new mark. -/
def prestable (he : a o = s i o) : PointedPrestableFamily (B) g (n + 1) where
  curve := L.D.src
  projection := q
  proper := by have := L.D.proper L.F.cover; infer_instance
  flat := L.F.flat L.d L.D
  lfp := L.F.lfp L.d L.D
  connected := L.connected
  reduced := L.F.reduction L.d L.D (fun M _ u => (E.prestable.geometricFibres M u).nodal)
  geometricFibres _ _ u := L.fibre u
  marks := L.w
  section_eq := L.section_eq
  disjoint := by
    have := L.D.proper L.F.cover
    intro j l hj
    exact StableReal.disjoint_over_local (q) _ _ (L.section_eq j) (L.section_eq l)
      (fun h => hj (L.distinct he h))
  smoothMarks j := (L.chart j).some.smooth

end Collision

end WP.AlgebraicGeometry.MarkedCurves.SepTree
