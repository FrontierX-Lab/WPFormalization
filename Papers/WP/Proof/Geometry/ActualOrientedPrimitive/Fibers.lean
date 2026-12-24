import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Quotient
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! The two-point fibers and an actual equivalence derived from the quotient.
The quotient itself remains the original deck-conjugacy quotient. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.Geometry.ActualOrientedPrimitive
open WP.External.HyperbolicPacking
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [hfree : IsCancelSMul Γ ℍ]

/-- A chosen orientation of the already existing unoriented representative. -/
def lift (u : Classes.Primitive Γ) : Primitive Γ := classOf Γ (Classes.representative Γ u)

omit hfree in
@[simp] theorem forget_lift (u : Classes.Primitive Γ) : forget Γ (lift Γ u) = u :=
  Classes.class_representative Γ u

omit hfree in
/-- Exactly two points, not merely an upper bound on the fiber. -/
theorem fiber_eq_pair (u : Classes.Primitive Γ) :
    {v : Primitive Γ | forget Γ v = u} = {lift Γ u, reverse Γ (lift Γ u)} := by
  ext v
  change forget Γ v = u ↔ v = lift Γ u ∨ v = reverse Γ (lift Γ u)
  simpa only [forget_lift] using forget_eq_iff Γ v (lift Γ u)

/-- The two points in every forgetful fiber are distinct. -/
theorem fiber_points_ne (u : Classes.Primitive Γ) : reverse Γ (lift Γ u) ≠ lift Γ u :=
  reverse_ne Γ (lift Γ u)

/-- The orientation bit is a consequence of the geometric no-fixed-point
result and the two quotient relations, rather than their replacement. -/
def fiberEquiv (u : Classes.Primitive Γ) : Bool ≃ {v : Primitive Γ // forget Γ v = u} := by
  classical
  let f : Bool → {v : Primitive Γ // forget Γ v = u} := fun b =>
    if b then ⟨reverse Γ (lift Γ u), by simp⟩ else ⟨lift Γ u, forget_lift Γ u⟩
  refine { toFun := f
           invFun := fun v => if v.val = lift Γ u then false else true
           left_inv := ?_
           right_inv := ?_ }
  · intro b
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte]
    · simp only [f, ↓reduceIte, fiber_points_ne, ↓reduceIte]
  · intro v
    apply Subtype.ext
    have hcases : v.val = lift Γ u ∨ v.val = reverse Γ (lift Γ u) :=
      (forget_eq_iff Γ v.val (lift Γ u)).mp (v.property.trans (forget_lift Γ u).symm)
    rcases hcases with hv | hv
    · simp only [hv, ↓reduceIte, f, Bool.false_eq_true]
    · simp only [hv, fiber_points_ne, ↓reduceIte, f]

/-- Literal cardinality two of the fiber type. -/
theorem card_fiber (u : Classes.Primitive Γ) :
    Nat.card {v : Primitive Γ // forget Γ v = u} = 2 := by
  rw [Nat.card_congr (fiberEquiv Γ u).symm]
  simp

/-- A global parametrization derived after constructing the actual quotient
and proving its fibers. It is used only to reindex full summable series. -/
def twoSheetEquiv : Classes.Primitive Γ × Bool ≃ Primitive Γ :=
  (Equiv.sigmaEquivProd _ _).symm |>.trans
    ((Equiv.sigmaCongrRight (fiberEquiv Γ)).trans (Equiv.sigmaFiberEquiv (forget Γ)))

@[simp] theorem forget_twoSheetEquiv (u : Classes.Primitive Γ) (b : Bool) :
    forget Γ (twoSheetEquiv Γ (u, b)) = u := (fiberEquiv Γ u b).property

@[simp] theorem length_twoSheetEquiv (u : Classes.Primitive Γ) (b : Bool) :
    length Γ (twoSheetEquiv Γ (u, b)) = Classes.length Γ u := by
  simp only [length, forget_twoSheetEquiv]

@[simp] theorem trace_twoSheetEquiv (u : Classes.Primitive Γ) (b : Bool) :
    trace Γ (twoSheetEquiv Γ (u, b)) = Classes.trace Γ u := by
  simp only [trace, forget_twoSheetEquiv]

end WP.Geometry.ActualOrientedPrimitive
