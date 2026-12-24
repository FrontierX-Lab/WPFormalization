import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Mathlib.LinearAlgebra.Dimension.Free

/-! The actual frame sections identify linearly with their homogeneous piece of the section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
  (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- The literal coefficient tuple of a homogeneous element is the ground-linear
section of its actual power. This comparison uses the original grading. -/
def actualAffineSectionRing_gradeCoordinates (d : ℕ) :
    actualAffinePowerSections q O u d ≃ₗ[R] actualAffineSectionRing_grade q O u d := by
  let a := actualAffineSectionRing_gradeInclusion q O u d
  let b := a.codRestrict (actualAffineSectionRing_grade q O u d) fun x => by
    rw [actualAffineSectionRing_grade_eq_range]
    exact ⟨x, rfl⟩
  refine LinearEquiv.ofBijective b ⟨?_, ?_⟩
  · intro x y h
    have hh : DirectSum.of (actualZariskiLinePowerSections O u) d x =
        DirectSum.of (actualZariskiLinePowerSections O u) d y := congrArg Subtype.val h
    have hd := congrArg (fun z : DirectSum ℕ (actualZariskiLinePowerSections O u) => z d) hh
    simpa only [DirectSum.of_eq_same] using hd
  · intro y
    have hy : y.val ∈ LinearMap.range a :=
      (congrArg (fun P : Submodule R (actualAffineSectionRing q O u) => y.val ∈ P)
        (actualAffineSectionRing_grade_eq_range q O u d)).mp y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

@[simp]
theorem actualAffineSectionRing_gradeCoordinates_val (d : ℕ)
    (x : actualAffinePowerSections q O u d) :
    (actualAffineSectionRing_gradeCoordinates q O u d x).val =
      actualAffineSectionRing_gradeInclusion q O u d x := rfl

end WP.AlgebraicGeometry.MarkedCurves
