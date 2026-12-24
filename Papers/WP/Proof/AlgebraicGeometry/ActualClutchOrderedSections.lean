import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSmoothSections
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Keep the original ordering on both sets of unglued marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {S Z : Scheme.{0}} {g d m l : ℕ}
    (A : PointedPrestableFamily S g (m + 1)) (B : PointedPrestableFamily S d (l + 1))
    (r : Z ⟶ S) (i : A.curve ⟶ Z) (j : B.curve ⟶ Z)

local notation "a" => A.marks (Fin.last m)
local notation "b" => B.marks (Fin.last l)

def marks : Fin (m + l) → (S ⟶ Z) :=
  Fin.addCases (fun t => A.marks t.castSucc ≫ i) (fun t => B.marks t.castSucc ≫ j)

theorem marks_section (hi : i ≫ r = A.projection) (hj : j ≫ r = B.projection)
    (t : Fin (m + l)) : marks A B i j t ≫ r = 𝟙 _ := by
  unfold marks
  cases t using Fin.addCases with
  | left t => rw [Fin.addCases_left, Category.assoc, hi, A.section_eq]
  | right t => rw [Fin.addCases_right, Category.assoc, hj, B.section_eq]

theorem same_side [IsClosedImmersion i] {x y : Fin (m + 1)} (h : x ≠ y) :
    Disjoint (Set.range (A.marks x ≫ i)) (Set.range (A.marks y ≫ i)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact Set.disjoint_left.mp (A.disjoint h) (Set.mem_range_self s)
    ⟨t, i.isClosedEmbedding.injective ht⟩

theorem cross (h : IsPullback (a) (b) i j) (x : Fin m) (y : Fin l) :
    Disjoint (Set.range (A.marks x.castSucc ≫ i)) (Set.range (B.marks y.castSucc ≫ j)) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨s, rfl⟩
  exact Set.disjoint_left.mp (disjoint_other h (A.disjoint (Fin.castSucc_ne_last x))) hz
    ⟨B.marks y.castSucc s, rfl⟩

theorem marks_disjoint [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPullback (a) (b) i j) :
    Pairwise fun x y => Disjoint (Set.range (marks A B i j x)) (Set.range (marks A B i j y)) := by
  intro x y hxy
  unfold marks
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right]
  · exact same_side A i (fun he => hxy (congrArg _ (Fin.castSucc_injective _ he)))
  · exact cross A B i j h _ _
  · exact (cross A B i j h _ _).symm
  · exact same_side B j (fun he => hxy (congrArg _ (Fin.castSucc_injective _ he)))

def marks_smooth [IsReduced Z] [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = A.projection) (hj : j ≫ r = B.projection)
    (h : IsPullback (a) (b) i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (t : Fin (m + l)) : SmoothSectionNeighbourhood r (marks A B i j t) := by
  unfold marks
  cases t using Fin.addCases with
  | left t =>
    rw [Fin.addCases_left]
    exact smooth _ r hi h hc (A.disjoint (Fin.castSucc_ne_last t)) (A.smoothMarks _)
  | right t =>
    rw [Fin.addCases_right]
    exact smooth _ r hj h.flip ((Set.union_comm _ _).trans hc)
      (B.disjoint (Fin.castSucc_ne_last t)) (B.smoothMarks _)

end WP.AlgebraicGeometry.MarkedCurves.Clutch
