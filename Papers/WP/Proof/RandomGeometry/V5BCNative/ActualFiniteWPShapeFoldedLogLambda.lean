import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeUnitLogLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFoldedQuotientRadials
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks

/-! The two folded physical radial log-lambdas agree identically in the
original ambient relative chart by their exact primitive transport. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [Fintype (Vertex (.inl ⟨s, x⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Γ" => R.val.cusps.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "K[" A "]" => kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)

set_option maxHeartbeats 950000 in
-- The retained cusp's original atlas frame and literal fixed word have dependent labels.
/-- On any retained folded triangle the actual two radial unit lambdas agree
in every relative parameter, for any choices of its three base cusp words. -/
theorem actual_finite_shape_folded_radial_log_lambdas_eq
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i)
    (j : Fin 3 → Fin (s.numLeaves + 2)) (d : Fin 3 → FreeGroup (LeafIndex s))
    (hVertex : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex S i (.inr t) k) (z : Coordinates s) :
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    actualFiniteShapeUnitLogLambda s z (w 1) (w 2) =
      actualFiniteShapeUnitLogLambda s z (w 0) (w 2) := by
  intro w
  let v := actualOriginQuotientFanVertex S i (.inr t)
  let Q := R.val.cusps.atlas.scaling (R.val.cusps.labels t.1)
  let f := R.val.cusps.atlas.generator (R.val.cusps.labels t.1)
  let c := actualFiniteShapePeripheralWord R.val t.1
  have hc : R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c) = f := by
    dsimp only [c,actualFiniteShapePeripheralWord]
    rw [MulEquiv.apply_symm_apply]
    apply (R.val.cusps.lift.equivalence).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (R.val.cusps.generator_eq _)
  have hMove : K[(f : SL(2, ℝ))] (v 0) = v 1 := by
    change K[(f : SL(2, ℝ))] (K[Q] (finiteKleinIdeal t.2.val.1)) =
      K[Q] (finiteKleinIdeal t.2.val.2)
    rw [actual_origin_retained_fan_pair_width_one S i h t]
    have hQ := atlas_generator_signed_frame Γ R.val.cusps.atlas (R.val.cusps.labels t.1)
    simpa only [zpow_one,Int.cast_one] using
      actual_retained_primitive_zpow_translates_ideal Q (f : SL(2, ℝ)) hQ (1 : ℤ) t.2.val.1
  have hOne : w 1 = c * w 0 * c⁻¹ := by
    apply actual_finite_shape_translated_words_eq_of_period_cusp hx R (j 0) (j 1) c (d 0) (d 1)
    rw [hc,hVertex 1,hVertex 0]
    exact hMove.symm
  have hPole : originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val t.1 1 1) = v 2 := by
    change originKleinPole (Q⁻¹ *
      (((R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val 1))⁻¹ : Γ) :
        SL(2, ℝ)) * 1) = K[Q] Complex.I
    simp only [map_one,inv_one,Subgroup.coe_one,mul_one,
      originKleinPole_eq_actual_ideal_point,inv_inv]
  have hTwo : w 2 = c := by
    simpa only [inv_one,one_mul,mul_one,c] using
      actual_finite_shape_translated_words_eq_of_shared_cusp hx R (j 2) t.1 (d 2) 1
        ((hVertex 2).trans hPole.symm)
  have he : w 2 = c * w 2 * c⁻¹ := by rw [hTwo]; group
  nth_rw 1 [hOne,he]
  exact actual_finite_shape_unit_log_lambda_conj s z (w 0) (w 2) c

end WP.V5.Brownian.BC.FiniteForestGeometry
