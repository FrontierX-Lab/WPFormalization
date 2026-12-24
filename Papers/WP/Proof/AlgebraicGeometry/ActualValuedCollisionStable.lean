import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCollisionPrestable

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

variable (φ : R →+* K)
local notation "y" => Spec.map (CommRingCat.ofHom φ)
local notation "I" => ProjectiveLineInfinity.embedding K

abbrev marks (u : k ⟶ B) (j : Fin (n + 1)) := sectionOver u _ (L.section_eq j)
abbrev down (u : k ⟶ B) := fibreMap u L.D.down (r := (p)) rfl

theorem retained (u : k ⟶ B) (j : Fin n) :
    L.marks u j.castSucc ≫ L.down u = fibreMarks E.prestable u j :=
  sectionOver_comp u L.D.down rfl (L.section_eq _) (E.prestable.section_eq j) (L.old j)

theorem exceptional (hd : φ L.d = 0) :
    ∃ C : Bubble (fibreMarks E.prestable (y) i) (L.down (y)), ∀ t : Fin 2,
      ∃ u, L.marks (y) u = Bubble.three t.castSucc ≫ C.tail := by
  obtain ⟨C,hC⟩ := L.F.change_bubble L.d φ L.D hd
  have ht : C.tail ≫ pullback.snd (q) (y) = π := by
    rw [← fibreMap_snd (y) L.D.down (r := (p)) rfl]
    exact C.tail_ground (sectionOver_snd _ _ _)
  have he (j : Fin (n + 1)) (x : R) (h : ∃ z, z ≫ L.F.tail L.d L.D = L.w j ∧
      z ≫ L.F.tailCoord L.d = value x) :
      L.marks (y) j = (value (φ x) ≫ I) ≫ C.tail := by
    obtain ⟨z,hz,hz'⟩ := h
    apply pullback.hom_ext
    · rw [marks,sectionOver_fst, Category.assoc, hC x z hz',hz]
    rw [marks,sectionOver_snd, Category.assoc,ht, EtaleAxis.infinity_sec]
  refine ⟨C,?_⟩
  intro t
  fin_cases t
  · exact ⟨i.castSucc,by rw [he _ 0 L.zero,map_zero]; rfl⟩
  exact ⟨Fin.last n,by rw [he _ 1 L.one,map_one]; rfl⟩

theorem stable [IsAlgClosed K] :
    Finite (MarkedFamilyIso (pullback.snd (q) (y)) (pullback.snd (q) (y))
      (L.marks (y)) (L.marks (y))) := by
  let := E.stable K (y)
  have ha : ∀ j, ∃ u, L.marks (y) u ≫ L.down (y) = fibreMarks E.prestable (y) j :=
    fun j => ⟨j.castSucc,L.retained (y) j⟩
  have hg : L.down (y) ≫ pullback.snd (p) (y) = pullback.snd (q) (y) :=
    fibreMap_snd _ _ rfl
  by_cases hd : φ L.d = 0
  · obtain ⟨C,hC⟩ := L.exceptional φ hd
    have := L.D.proper L.F.cover
    have := atWorstNodal_isReduced _ (L.fibre (y)).nodal
    exact Bubble.stable i C (y ≫ Spec.algebraMap ℂ R)
      (E.prestable.geometricFibres K (y)) hg (second_projection _ _)
      (fun j => sectionOver_snd _ _ _)
      (cartesianPrestableFamily E.prestable (y)).disjoint ha hC
  have := L.F.unchanged_fibre L.d φ L.D hd
  exact Bubble.finite_refine (asIso (L.down (y))) hg ha

variable [IsDomain R] [ValuationRing R]

/-- A stable model over the original valuation ring with one extra marked point. -/
def family (he : a o = s i o) : StableMarkedCurveFamily (B) g (n + 1) where
  prestable := L.prestable he
  stable := by
    intro M _ _ u
    obtain ⟨b,rfl⟩ := Spec.map_surjective u
    exact L.stable b.hom

end Collision

end WP.AlgebraicGeometry.MarkedCurves.SepTree
