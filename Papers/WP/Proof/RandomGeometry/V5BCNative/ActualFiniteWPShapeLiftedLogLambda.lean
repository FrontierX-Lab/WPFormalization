import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeUnitLogLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeContactJets

/-! The derivative of a side in an actual physical cuff contact is exactly
the derivative of its original quotient-side log-lambda. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups UpperHalfPlane
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Cell" => ActualOriginQuotientFanCell S i

omit inst in
private theorem actual_finite_shape_cusp_row_change_frame {y : Coordinates s}
    (R' : FiniteRealization ⟨s, y⟩) (p : Fin (s.numLeaves + 2))
    (w : FreeGroup (LeafIndex s)) (F : SL(2, ℝ)) :
    actualFiniteShapeUnitCuspAxialRow R' p w F =
      actualFiniteShapeUnitCuspAxialRow R' p w 1 * F := by
  simp only [actualFiniteShapeUnitCuspAxialRow,mul_one]

set_option maxHeartbeats 1300000 in
-- Both chosen names of an actual corner reduce to the same fixed peripheral word.
/-- The exact side log-lambda germ of a deck lift equals the smooth
fixed-word expression of the original untranslated quotient side. -/
theorem actual_finite_shape_lifted_side_log_lambda_eventuallyEq
    (t : ActualOriginLiftedFanCell S i) (k l : Fin 3)
    (j j' : Fin 2 → Fin (s.numLeaves + 2)) (d d' : Fin 2 → FreeGroup (LeafIndex s))
    (hBase : ∀ a, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j a) (d a) 1) =
      actualOriginQuotientFanVertex S i t.1 (![k, l] a))
    (hLift : ∀ a, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j' a) (d' a) 1) =
      actualOriginLiftedFanVertex S i t (![k, l] a))
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ r, ActualFiniteNormalizedRealization ⟨⟨s, (Y r).val⟩, (Y r).property⟩)
    (z : ℝ → Coordinates s)
    (hZ : ∀ᶠ r in 𝓝 0, z r = bcFiniteForestLogLambdaRatios s (Y r).val)
    (F : ℝ → SL(2, ℝ)) :
    let a (p : Fin 2) := d p * actualFiniteShapePeripheralWord R.val (j p) * (d p)⁻¹
    (fun r => Real.log (actualOriginPhysicalLambda
      (actualFiniteShapeUnitCuspAxialRow (T r).val (j' 0) (d' 0) (F r))
      (actualFiniteShapeUnitCuspAxialRow (T r).val (j' 1) (d' 1) (F r)))) =ᶠ[𝓝 0]
      fun r => actualFiniteShapeUnitLogLambda s (z r) (a 0) (a 1) := by
  intro a
  let b (p : Fin 2) := d' p * actualFiniteShapePeripheralWord R.val (j' p) * (d' p)⁻¹
  let E := actualFiniteShapeWordEquiv x R.val
  let c := E.symm (R.val.cusps.lift.equivalence t.2)
  have hc : R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c) = t.2 := by
    simp only [c,E,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
  have hWord (p : Fin 2) : b p = c * a p * c⁻¹ := by
    apply actual_finite_shape_translated_words_eq_of_period_cusp hx R (j p) (j' p) c (d p) (d' p)
    rw [hc,hLift p,hBase p]
    exact actual_origin_lifted_fan_vertex_eq_deck S i t.1 t.2 (![k, l] p)
  filter_upwards [hZ] with r hr
  change Real.log (actualOriginPhysicalLambda
    (actualFiniteShapeUnitCuspAxialRow (T r).val (j' 0) (d' 0) (F r))
    (actualFiniteShapeUnitCuspAxialRow (T r).val (j' 1) (d' 1) (F r))) = _
  rw [actual_finite_shape_cusp_row_change_frame (T r).val (j' 0) (d' 0) (F r),
    actual_finite_shape_cusp_row_change_frame (T r).val (j' 1) (d' 1) (F r),
    actual_origin_physical_lambda_right_frame,hr,
    ←actual_finite_shape_unit_log_lambda_readout hx (Y r).property R (T r)
      (j' 0) (j' 1) (d' 0) (d' 1)]
  change actualFiniteShapeUnitLogLambda s
    (bcFiniteForestLogLambdaRatios s (Y r).val) (b 0) (b 1) = _
  rw [hWord 0,hWord 1,actual_finite_shape_unit_log_lambda_conj]

end WP.V5.Brownian.BC.FiniteForestGeometry
