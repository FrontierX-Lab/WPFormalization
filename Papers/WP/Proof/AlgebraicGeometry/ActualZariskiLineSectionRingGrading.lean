import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRing
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! The actual section ring carries its original homogeneous submodules
as an internal grading that can be used in the Scheme Proj construction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualZariskiLineSectionRing O u
private abbrev functionRing (X : Scheme.{0}) : CommRingCat := Γ(X, ⊤)
local notation "R" => (functionRing X)

/-- The relative scalar action on the actual section ring is the
original structural map concentrated in degree zero. -/
instance actualZariskiLineSectionRing_algebra : Algebra R A :=
  (actualZariskiLineSectionRing_structureMap O u).toAlgebra

/-- The actual homogeneous section sits linearly in the total section ring. -/
def actualZariskiLineSectionRing_gradeInclusion (n : ℕ) : Grade n →ₗ[R] A where
  __ := DirectSum.of Grade n
  map_smul' r a := by
    change (DirectSum.of Grade n (r • a) : A) =
      @Mul.mul A _ (actualZariskiLineSectionRing_structureMap O u r) (DirectSum.of Grade n a)
    exact (actualZariskiLineSectionRing_structureMap_mul_of O u r n a).symm

/-- The original n-th power section module inside the actual section ring. -/
def actualZariskiLineSectionRing_grade (n : ℕ) : Submodule R A :=
  LinearMap.range (actualZariskiLineSectionRing_gradeInclusion O u n)

/-- The internal homogeneous part recovers the actual original section module. -/
def actualZariskiLineSectionRing_gradeEquiv (n : ℕ) :
    Grade n ≃ₗ[R] actualZariskiLineSectionRing_grade O u n :=
  LinearEquiv.ofInjective (actualZariskiLineSectionRing_gradeInclusion O u n)
    (DirectSum.of_injective (β := Grade) n)

private theorem gradeEquiv_value (n : ℕ) (a : Grade n) :
    ((actualZariskiLineSectionRing_gradeEquiv O u n a :
      actualZariskiLineSectionRing_grade O u n) : A) = DirectSum.of Grade n a := rfl

local instance : SetLike.GradedMonoid (actualZariskiLineSectionRing_grade O u) where
  one_mem := ⟨GradedMonoid.GOne.one, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨actualZariskiLinePowerSections_mul O u a b,
      (actualZariskiLineSectionRing_of_mul_of O u a b).symm⟩

@[instance_reducible] private def gradeDecomposition :
    DirectSum.Decomposition (actualZariskiLineSectionRing_grade O u) := by
  let G := actualZariskiLineSectionRing_grade O u
  let e := actualZariskiLineSectionRing_gradeEquiv O u
  let d : A →+ ⨁ n : ℕ, G n :=
    DirectSum.toAddMonoid fun n => (DirectSum.of (fun n => G n) n).comp (e n).toAddMonoidHom
  refine DirectSum.Decomposition.ofAddHom (ι := ℕ) (ℳ := G) d ?_ ?_
  · apply DirectSum.addHom_ext (β := Grade)
    intro n a
    change DirectSum.coeAddMonoidHom G (d (DirectSum.of Grade n a)) = DirectSum.of Grade n a
    rw [show d (DirectSum.of Grade n a) = DirectSum.of (fun n => G n) n (e n a) from
      DirectSum.toAddMonoid_of _ n a]
    rw [DirectSum.coeAddMonoidHom_of]
    exact gradeEquiv_value O u n a
  · apply DirectSum.addHom_ext (β := fun n => G n)
    intro n x
    change d (DirectSum.coeAddMonoidHom G (DirectSum.of (fun n => G n) n x)) =
      DirectSum.of (fun n => G n) n x
    rw [DirectSum.coeAddMonoidHom_of]
    obtain ⟨a, rfl⟩ := (e n).surjective x
    rw [gradeEquiv_value]
    exact DirectSum.toAddMonoid_of _ n a

/-- The section-ring grading uses the original powers of the actual
line. It supplies the homogeneous submodules used by Scheme Proj. -/
instance actualZariskiLineSectionRing_gradedAlgebra :
    GradedAlgebra (actualZariskiLineSectionRing_grade O u) :=
  { (inferInstance : SetLike.GradedMonoid (actualZariskiLineSectionRing_grade O u)),
    gradeDecomposition O u with }

end WP.AlgebraicGeometry
