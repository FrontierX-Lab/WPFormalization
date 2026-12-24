import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses

/-! An actual placed primitive parabolic word determines the exact
native cusp class through the ambient promotion of its own matrix. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z

/-- The original ambient representative and its literal matrix identify
a unique intrinsic cusp's signed primitive word. -/
theorem native_named_cusp_primitive_signed_of_ambient_matrix
    (a : D) (q : primitiveParabolics Δ) (i : ParabolicCuspClass D)
    (hA : (a : SL(2, ℝ)) = (q.val : SL(2, ℝ)))
    (hLabel : finiteCutCuspClassMap Δ F z hz i = Quotient.mk (parabolicCuspSetoid Δ) q) :
    ∃ b : D, a = b * (cuspClassPrimitive D i).val * b⁻¹ ∨
      a = b * (cuspClassPrimitive D i).val⁻¹ * b⁻¹ := by
  have ha : a ∈ primitiveParabolics D := by
    refine ⟨?_,?_,?_⟩
    · intro h
      exact q.property.1 (Subtype.ext (hA.symm.trans (congrArg Subtype.val h)))
    · change |Matrix.trace (a : SL(2, ℝ)).val| = 2
      rw [hA]
      exact q.property.2.1
    · intro b n hn hb
      let b' : Δ := ⟨b.val,pieceGroup_le Δ F z b.property⟩
      apply q.property.2.2 b' n hn
      exact Subtype.ext ((congrArg (fun d : D => d.val) hb).trans hA)
  let p : primitiveParabolics D := ⟨a,ha⟩
  have hp : promotePieceParabolic Δ F z hz p = q := Subtype.ext (Subtype.ext hA)
  have hClass : Quotient.mk (parabolicCuspSetoid D) p = i := by
    apply finiteCutCuspClassMap_injective Δ F z hz
    rw [hLabel]
    change Quotient.mk (parabolicCuspSetoid Δ) (promotePieceParabolic Δ F z hz p) = _
    rw [hp]
  exact (parabolicCuspClass_eq_iff D (cuspClassPrimitive D i) p).mp
    ((Quotient.out_eq i).trans hClass.symm)

end WP.V5.Local.MarkedReference
