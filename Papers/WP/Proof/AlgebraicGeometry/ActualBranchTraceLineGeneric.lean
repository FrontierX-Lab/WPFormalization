import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericConditions
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceUnramifiedAway
/-! Restriction of the generic line cover to the local model at its branch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra


open IntegralCover

variable {V A U B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [CommRing U] [CommRing B]
    [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra A U] [IsLocalization (Algebra.algebraMapSubmonoid A V⁰) U]
    [Algebra A B] (p : V[X]) [IsLocalization.Away p A] (hp : IsUnit (p.eval 0))

local notation "x₀" => algebraMap A U (algebraMap V[X] A X)
local notation "origCover" => U ⊗[A] B

include U hp
set_option maxHeartbeats 1800000 in
-- One base change both inverts the vertical elements and restricts the punctured line.
theorem line_generic [Algebra ℂ V] (hi : Injective (algebraMap A B))
    [IsDedekindDomain (origCover)]
    [Algebra.FormallyUnramified (Localization.Away (x₀))
      (Localization.Away (x₀) ⊗[U] (origCover))] : LineGeneric V A B := by
  intro R _ _ _ _ _ _ _ _
  let L := R ⊗[A] U
  let G := L ⊗[R] (R ⊗[A] B)
  obtain ⟨hl,hj,hd,M,hM,hm⟩ := generic_base (A := A) (R := R) (U := U) p hp
  obtain ⟨j,hj',hg,_⟩ := generic_change (A := A) (R := R) (B := B) (S := L) M
  let q : ℚ →+* L := (algebraMap R L).comp ((algebraMap V R).comp
    ((algebraMap ℂ V).comp (algebraMap ℚ ℂ)))
  have hb := tensor_inj (U := U) (Algebra.algebraMapSubmonoid A V⁰) hi
  refine ⟨L,inferInstance,inferInstance,hl,hj,hd,⟨q.toAlgebra⟩,
    restrict_dedekind (G := G) M hM hb,?_⟩
  have he : algebraMap R L (algebraMap V[X] R X) = algebraMap U L (x₀) := by
    rw [IsScalarTower.algebraMap_apply V[X] A R,← IsScalarTower.algebraMap_apply A R L,
      ← IsScalarTower.algebraMap_apply A U L]
  let goal := fun x : L => Algebra.FormallyUnramified (Localization.Away x)
    (Localization.Away x ⊗[L] G)
  exact (congrArg goal he).mpr (unramified_away (S := L) (D := origCover) (H := G) M (x₀))

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
