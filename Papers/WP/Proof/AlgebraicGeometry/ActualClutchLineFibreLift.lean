import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionLine
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkedLineNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover

/-! The actual fibre line is closed in the marked source fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem Drop.line_fibre {A : StableMarkedCurveFamily S g (n + 1)}
    (D : Drop A) (i : Fin n) (x : pt K ⟶ S)
    (j : L ⟶ A.prestable.curve) (hj : IsPullback j π D.c (x ≫ D.old.prestable.marks i)) :
    ∃ l : L ⟶ pullback A.prestable.projection x, IsClosedImmersion l ∧
      l ≫ pullback.fst A.prestable.projection x = j ∧
      l ≫ pullback.snd A.prestable.projection x = π := by
  let l := pullback.lift j π (show j ≫ A.prestable.projection = π ≫ x by
    rw [← D.over_base, ← Category.assoc, hj.w, Category.assoc, Category.assoc,
      D.old.prestable.section_eq, Category.comp_id])
  let t := cartesianMarks D.old.prestable.projection x D.old.prestable.marks
    D.old.prestable.section_eq i
  have h : l ≫ fibreMap x D.c D.over_base = π ≫ t := by
    unfold l t
    apply pullback.hom_ext
    · rw [Category.assoc, fibreMap_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, cartesianMarks_fst, hj.w]
    rw [Category.assoc, fibreMap_snd, pullback.lift_snd, Category.assoc,
      cartesianMarks_snd, Category.comp_id]
  have H : IsPullback l π (fibreMap x D.c D.over_base) t := by
    apply IsPullback.of_right _ h (fibreMap_pullback x D.c D.over_base).flip
    unfold l t
    rw [pullback.lift_fst, cartesianMarks_fst]
    exact hj
  refine ⟨l,?_,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
  exact MorphismProperty.of_isPullback H.flip
    (stableMarked_section_isClosedImmersion (cartesianStableFamily D.old x) i)

theorem line_fibre_mark (A : StableMarkedCurveFamily S g n) (x : pt K ⟶ S)
    (l : L ⟶ pullback A.prestable.projection x)
    (hl : l ≫ pullback.snd A.prestable.projection x = π)
    (i : Fin n) (v : pt K ⟶ L) (hv : v ≫ π = 𝟙 _)
    (hi : v ≫ l ≫ pullback.fst A.prestable.projection x = x ≫ A.prestable.marks i) :
    v ≫ l = (cartesianStableFamily A x).prestable.marks i := by
  change v ≫ l = cartesianMarks _ _ A.prestable.marks A.prestable.section_eq i
  apply pullback.hom_ext
  · rw [Category.assoc, hi, cartesianMarks_fst]
  rw [Category.assoc, hl, hv, cartesianMarks_snd]

theorem line_mark_nondegenerate (A : StableMarkedCurveFamily S g (n + 1))
    (l : L ⟶ A.prestable.curve) (i : Fin n) (u v : S ⟶ L)
    (hu : u ≫ l = A.prestable.marks 0) (hv : v ≫ l = A.prestable.marks i.succ)
    (z : S) : ¬ (Set.range l).Subsingleton := by
  intro he
  apply Set.disjoint_left.mp (A.prestable.disjoint (Fin.succ_ne_zero i).symm)
    (Set.mem_range_self z)
  refine ⟨z,?_⟩
  rw [← hu, ← hv]
  exact he (Set.mem_range_self (v z)) (Set.mem_range_self (u z))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
