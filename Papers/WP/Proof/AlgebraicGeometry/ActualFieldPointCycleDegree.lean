import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The degree of an actual zero-cycle on a rational point and the exact
residue-degree factor under the pushforward of a field-valued point. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u
variable (K : Type u) [Field K]

/-- Evaluation at the unique closed point computes the degree, and the
inverse gives its unique cycle of the prescribed degree. -/
def actualFieldPointCycleDegree : AlgebraicCycle (Spec (CommRingCat.of K)) ℤ ≃+ ℤ where
  toFun c := c default
  invFun d := by
    classical
    exact Function.locallyFinsuppWithin.single default d
  left_inv c := by
    classical
    ext x
    have h : x = (default : Spec (CommRingCat.of K)) := Subsingleton.elim _ _
    rw [h]
    simp
  right_inv d := by
    classical
    simp
  map_add' _ _ := rfl

/-- The fundamental zero-cycle of the actual integral field point. -/
def actualFieldPointFundamentalCycle : AlgebraicCycle (Spec (CommRingCat.of K)) ℤ :=
  (actualFieldPointCycleDegree K).symm 1

@[simp]
theorem actualFieldPointFundamentalCycle_degree :
    actualFieldPointCycleDegree K (actualFieldPointFundamentalCycle K) = 1 :=
  (actualFieldPointCycleDegree K).apply_symm_apply _

/-- The degree of the actual proper pushforward is the source degree
times the residue degree attached to the unique source point. -/
theorem actualFieldPointCycleDegree_pushforward {L : Type u} [Field L]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (c : AlgebraicCycle (Spec (CommRingCat.of L)) ℤ) :
    actualFieldPointCycleDegree K (AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) c) =
      actualFieldPointCycleDegree L c * (f.residueDegree default : ℤ) := by
  classical
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) c default = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  have hall : f ⁻¹' {(default : Spec (CommRingCat.of K))} = Set.univ := by
    ext x
    simp [Subsingleton.elim (f x) default]
  rw [hall, finsum_mem_univ]
  rw [finsum_unique]
  change c default * _ = c default * _
  simp [AlgebraicCycle.mapCoeff]

end WP.AlgebraicGeometry
