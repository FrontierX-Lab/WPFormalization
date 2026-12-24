import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeUnitLogLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFoldedQuotientRadials
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks

/-! The two physical radial sides of a retained folded quotient triangle
are the same fixed cusp pair under its literal width-one deck generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding

private theorem finite_shape_unit_log_lambda_symmetric (s : Shape) (z : Coordinates s)
    (a b : FreeGroup (LeafIndex s)) :
    actualFiniteShapeUnitLogLambda s z a b = actualFiniteShapeUnitLogLambda s z b a := by
  unfold actualFiniteShapeUnitLogLambda actualOriginUnitLambdaSquareTrace
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm]
  congr 3
  ring

/-- The actual retained width-one peripheral identifies the two radial cusp
pairs of the source triangle in every ambient relative coordinate. -/
theorem actual_finite_wp_folded_radial_log_lambdas_eq_of_width {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (i : Fin (s.numLeaves + 2)) (t : ActualOriginNullFanCell R.val.cusps i)
    (hWidth : t.2.val.2 = t.2.val.1 + 1) (j : Fin 3 → Fin (s.numLeaves + 2))
    (d : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex R.val.cusps i (.inr t) k) :
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    ∀ z, actualFiniteShapeUnitLogLambda s z (w 1) (w 2) =
      actualFiniteShapeUnitLogLambda s z (w 2) (w 0) := by
  intro w z
  let S := R.val.cusps
  let p := actualFiniteShapePeripheralWord R.val t.1.val
  let g := S.atlas.generator (S.labels t.1)
  let A := S.atlas.scaling (S.labels t.1)
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
  let v := actualOriginQuotientFanVertex S i (.inr t)
  let M (k : Fin 3) := actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1
  have hMove : kleinAction G (v 0) = v 1 := by
    let _ := S.discrete
    let _ := S.free
    have hA := atlas_generator_signed_frame S.lift.group S.atlas (S.labels t.1)
    change kleinAction G (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
      (finiteKleinIdeal t.2.val.1)) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (finiteKleinIdeal t.2.val.2)
    rw [hWidth]
    simpa only [zpow_one,Int.cast_one] using
      actual_retained_primitive_zpow_translates_ideal A (g : SL(2, ℝ)) hA (1 : ℤ) t.2.val.1
  have hPrimitive : S.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val p) = g := by
    dsimp only [p,actualFiniteShapePeripheralWord,g]
    rw [MulEquiv.apply_symm_apply]
    apply S.lift.equivalence.injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (S.generator_eq t.1)
  have hApex : originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val t.1.val 1 1) = v 2 := by
    simp only [actualFiniteShapeUnitCuspAxialRow,map_one,inv_one,Subgroup.coe_one,mul_one,
      originKleinPole_eq_actual_ideal_point,inv_inv]
    rfl
  have hApexWord : w 2 = p := by
    have he := actual_finite_shape_translated_words_eq_of_shared_cusp hx R (j 2) t.1.val (d 2) 1
      ((hPole 2).trans hApex.symm)
    simpa only [w,p,one_mul,inv_one,mul_one] using he
  have hM' : actualFiniteShapeUnitCuspAxialRow R.val (j 0) (p * d 0) 1 =
      M 0 * (g : SL(2, ℝ))⁻¹ := by
    rw [actual_finite_shape_unit_cusp_axial_row_deck]
    change R.val.cusps.lift.equivalence.symm
      (actualFiniteShapeWordEquiv x R.val p) = g at hPrimitive
    simp only [hPrimitive,Subgroup.coe_inv,mul_one,actualFiniteShapeUnitCuspAxialRow,M]
  have hPole' : originKleinPole
      (actualFiniteShapeUnitCuspAxialRow R.val (j 0) (p * d 0) 1) = v 1 := by
    rw [hM',originKleinPole_precompose,hPole 0,hMove]
  have hOtherWord : w 1 = p * w 0 * p⁻¹ := by
    have he := actual_finite_shape_translated_words_eq_of_shared_cusp hx R (j 1) (j 0) (d 1)
      (p * d 0) ((hPole 1).trans hPole'.symm)
    exact he.trans (by dsimp only [w]; group)
  calc
    actualFiniteShapeUnitLogLambda s z (w 1) (w 2) =
      actualFiniteShapeUnitLogLambda s z (p * w 0 * p⁻¹) (p * w 2 * p⁻¹) := by
        rw [hOtherWord,hApexWord]
        simp only [mul_assoc,mul_inv_cancel,mul_one]
    _ = actualFiniteShapeUnitLogLambda s z (w 0) (w 2) :=
      actual_finite_shape_unit_log_lambda_conj s z _ _ _
    _ = actualFiniteShapeUnitLogLambda s z (w 2) (w 0) :=
      finite_shape_unit_log_lambda_symmetric s z _ _


/-- Generic retained fan geometry gives equal physical radial log lambdas. -/
theorem actual_finite_wp_folded_radial_log_lambdas_eq {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (i : Fin (s.numLeaves + 2)) (h : ActualOriginGenericLabelledGeometry R.val.cusps)
    (t : ActualOriginNullFanCell R.val.cusps i) (j : Fin 3 → Fin (s.numLeaves + 2))
    (d : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex R.val.cusps i (.inr t) k) :
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    ∀ z, actualFiniteShapeUnitLogLambda s z (w 1) (w 2) =
      actualFiniteShapeUnitLogLambda s z (w 2) (w 0) :=
  actual_finite_wp_folded_radial_log_lambdas_eq_of_width hx R i t
    (actual_origin_retained_fan_pair_width_one R.val.cusps i h t) j d hPole

/-- The physical FN contraction loses no term when the folded triangles are
removed: their two actual radial derivatives agree for both paths. -/
theorem actual_finite_wp_folded_radial_variations_cancel_of_width {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (i : Fin (s.numLeaves + 2)) (t : ActualOriginNullFanCell R.val.cusps i)
    (hWidth : t.2.val.2 = t.2.val.1 + 1) (j : Fin 3 → Fin (s.numLeaves + 2))
    (d : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex R.val.cusps i (.inr t) k) (u v : ℝ → Coordinates s) :
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    let l (p : ℝ → Coordinates s) (k : Fin 3) :=
      deriv (fun r => actualFiniteShapeUnitLogLambda s (p r) (w k) (w (k+1))) 0
    actualOriginCyclicLogLambdaPair (l u) (l v) = 0 := by
  intro w l
  have hEq := actual_finite_wp_folded_radial_log_lambdas_eq_of_width hx R i t hWidth j d hPole
  have he (p : ℝ → Coordinates s) : l p 1 = l p 2 := by
    have h : (fun r => actualFiniteShapeUnitLogLambda s (p r) (w 1) (w 2)) =
        (fun r => actualFiniteShapeUnitLogLambda s (p r) (w 2) (w 0)) := funext fun r => hEq (p r)
    exact congrArg (fun f : ℝ → ℝ => deriv f 0) h
  exact actual_origin_log_lambda_folded_pair _ _ (he u) (he v)

/-- The folded triangles cancel on the original generic labelled locus. -/
theorem actual_finite_wp_folded_radial_variations_cancel {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (i : Fin (s.numLeaves + 2)) (h : ActualOriginGenericLabelledGeometry R.val.cusps)
    (t : ActualOriginNullFanCell R.val.cusps i) (j : Fin 3 → Fin (s.numLeaves + 2))
    (d : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex R.val.cusps i (.inr t) k) (u v : ℝ → Coordinates s) :
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    let l (p : ℝ → Coordinates s) (k : Fin 3) :=
      deriv (fun r => actualFiniteShapeUnitLogLambda s (p r) (w k) (w (k+1))) 0
    actualOriginCyclicLogLambdaPair (l u) (l v) = 0 :=
  actual_finite_wp_folded_radial_variations_cancel_of_width hx R i t
    (actual_origin_retained_fan_pair_width_one R.val.cusps i h t) j d hPole u v

end WP.V5.Brownian.BC.FiniteForestGeometry
