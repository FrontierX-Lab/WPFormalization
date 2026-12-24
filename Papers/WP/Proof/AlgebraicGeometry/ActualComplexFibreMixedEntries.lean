import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMatrixProjection

/-! Only the mixed horizontal and vertical entries enter the top degree comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

open scoped TensorProduct
open Equiv

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

section Coefficients

variable (h : e = d + 1) (V : FiniteCover Q M) (U : FiniteCover P N)
    (D : Subdivision e M N) (β : (realDiagram S).forms 4) (γ : (realDiagram R).forms 2)


abbrev Slots (d : ℕ) := Fin (2 * d) × Fin (2 * d) → ℝ

def mixed : Four e →ₗ[ℝ] Slots d where
  toFun w p := w ![horizontal h p.1, horizontal h p.2, vertical h 0, vertical h 1]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mixed_factor (f : Four e →L[ℝ] ℝ)
    (hf : ∀ w, mixed h w = 0 → f w = 0) :
    ∃ ℓ : Slots d →L[ℝ] ℝ, ∀ w, ℓ (mixed h w) = f w := by
  let L := mixed h
  obtain ⟨t,ht⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,w,rfl⟩
      exact ⟨w,rfl⟩))
  obtain ⟨k,hk⟩ := (f.toLinearMap.comp t).exists_extend
  refine ⟨LinearMap.toContinuousLinearMap k,fun w => ?_⟩
  have he : k (L w) = f (t (L.rangeRestrict w)) :=
    LinearMap.congr_fun hk (L.rangeRestrict w)
  refine he.trans (sub_eq_zero.mp ?_)
  rw [← map_sub]
  apply hf
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun ht (L.rangeRestrict w))

theorem mixed_wedge {q : ℕ} (hd : 2 + q = 2 * d) (he : 4 + q = 2 * e)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) :
    ∃ ℓ : Slots d →L[ℝ] ℝ, ∀ w : Four e, ℓ (mixed h w) =
      actualRealContinuousWedge 4 q w (A.compContinuousLinearMap (projection h))
        (fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)) := by
  let a := A.compContinuousLinearMap (projection h)
  let v := fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)
  let f : Four e →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ (RealModel e) ℝ v).comp
    ((actualRealContinuousWedge 4 q).flip a)
  apply mixed_factor h f
  intro w hw
  have hc := vertical_ext h w 0 (fun i j => congrFun hw (i,j))
  exact (projected_square h hd he w 0 hc A).trans (by rw [map_zero]; rfl)

end Coefficients

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
