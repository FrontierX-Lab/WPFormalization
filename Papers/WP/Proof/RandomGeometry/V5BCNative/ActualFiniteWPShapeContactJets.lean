import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuffPoleRows
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuffPeriod

/-! Every actual physical cuff contact along an original strict coordinate
path has its physical pole, row scale and side log-lambda derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Γ" => R.val.cusps.lift.group

set_option maxHeartbeats 1600000 in
-- The moving cuff frame, the base atlas and an arbitrary normalization of the path coincide on poles.
/-- The unit-width rows of any true crossed triangle supply its physical
contact jets, including the exact side log-lambda and cooriented rates. -/
theorem actual_finite_shape_physical_contact_jets
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : ActualOriginLiftedFanCell S i)
    (hAxis : ∃ r, klein ((conjugator (γ : SL(2, ℝ)) hγ) • axis r) ∈
      actualOriginLiftedFanTriangle S i t)
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (hBase : z 0 = bcFiniteForestLogLambdaRatios s x)
    (hZ : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val)
    (E : ℝ → SL(2, ℝ)) (hE₀ : E 0 = 1) (hE : ∀ j k, ContDiffAt ℝ 1 (fun t => E t j k) 0)
    (ε : ℝ) :
    let V := conjugator (γ : SL(2, ℝ)) hγ
    ∃ (v w : Fin 3 → ℝ) (J : ActualOriginContactCuspJets v w ε)
      (n : Fin 3 → Fin (s.numLeaves + 2)) (d : Fin 3 → FreeGroup (LeafIndex s)),
      (∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (n k) (d k) 1) =
        actualOriginLiftedFanVertex S i t (k + J.rotation)) ∧
      (∀ k, J.pole k = actualOriginCuspRowPosition
        (actualFiniteShapeUnitCuspAxialRow R.val (n k) (d k) V)) ∧
      (∀ᶠ r in 𝓝 0, ∀ k, J.row k r =
        actualFiniteShapeUnitCuspAxialRow (T r).val (n k) (d k) (V * E r)) ∧
      (∀ k, HasDerivAt (fun r => Real.log (actualOriginPhysicalLambda
        (actualFiniteShapeUnitCuspAxialRow (T r).val (n k) (d k) (V * E r))
        (actualFiniteShapeUnitCuspAxialRow (T r).val (n (k + 1)) (d (k + 1)) (V * E r))))
        (v (k + J.rotation)) 0) := by
  intro V
  obtain ⟨rotation,n,d,hVerts,hLower,hNonzero,hLt,hGt,hNeg,hPos,_⟩ :=
    actual_finite_shape_cuff_tile_oriented_poles hx R i γ hγ t hAxis
  let A (k : Fin 3) := actualFiniteShapeUnitCuspAxialRow R.val (n k) (d k) V
  let M (k : Fin 3) (r : ℝ) := actualFiniteShapeUnitCuspAxialRow (T r).val (n k) (d k) (V * E r)
  let P (k : Fin 3) := actualOriginCuspRowPosition (A k)
  let X (k : Fin 3) := actualOriginCuspRowPosition (M k 0)
  let b (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (n k) * (d k)⁻¹
  let B (k : Fin 3) := V⁻¹ * actualFiniteShapeRelativeWordSL s (z 0) (b k) * V
  have hB (k : Fin 3) : B k 1 0 ≠ 0 := by
    dsimp only [B]
    rw [hBase]
    exact actual_finite_shape_axial_cusp_word_lower_left_ne_zero hx R (n k) (d k) V (hLower k)
  have hRead (k : Fin 3) : X k = P k := by
    have hR : project (A k) * project (B k) * (project (A k))⁻¹ = project (unipotent 1) := by
      dsimp only [B]
      rw [hBase]
      exact actual_finite_shape_unit_cusp_axial_row_normalizes hx hx R R (n k) (d k) V
    have hT : project (M k 0) * project (B k) * (project (M k 0))⁻¹ = project (unipotent 1) := by
      dsimp only [M,B]
      rw [hE₀,mul_one,hZ.self_of_nhds]
      exact actual_finite_shape_unit_cusp_axial_row_normalizes hx (Y 0).property R (T 0)
        (n k) (d k) V
    exact (actual_origin_fn_axial_row_readouts_eq_of_normalized_peripheral
      (M k 0) (A k) (project (B k)) 1 one_ne_zero hT hR).1
  have hJets (k : Fin 3) : ∃ q r : ℝ,
      (∀ᶠ t in 𝓝 0, M k t 1 0 ≠ 0) ∧
      HasDerivAt (fun t => actualOriginCuspRowPosition (M k t)) q 0 ∧
      HasDerivAt (fun t => actualOriginCuspRowLogScale (M k t)) r 0 := by
    obtain ⟨q,r,hFin,hP,hU,_⟩ := actual_finite_shape_unit_cusp_jets_in_moving_axial_frame
      hx R Y T z hz hZ (n k) (d k) V E hE₀ hE (hB k)
      (by change X k ≠ 0; rw [hRead k]; exact hNonzero k)
    exact ⟨q,r,hFin,hP,hU⟩
  choose q r hFin hP hU using hJets
  let lVar (k : Fin 3) := actualOriginFiniteLogLambdaVariation (X k) (X (k+1))
    (q k) (q (k+1)) (r k) (r (k+1))
  let v (k : Fin 3) := lVar (k - rotation)
  let w (k : Fin 3) := actualOriginCoorientedCrossingRate ε
    (X (k - rotation)) (X ((k - rotation) + 1))
  have hLx : X 0 < X 1 := by rw [hRead 0,hRead 1]; exact hLt
  have hRx : X 1 < X 2 := by rw [hRead 1,hRead 2]; exact hGt
  have hDifferent (k : Fin 3) : X k ≠ X (k+1) := by
    fin_cases k
    · exact hLx.ne
    · exact hRx.ne
    · exact (hLx.trans hRx).ne.symm
  have hVariation (k : Fin 3) : HasDerivAt
      (fun r => Real.log (actualOriginPhysicalLambda (M k r) (M (k + 1) r)))
      (v (k+rotation)) 0 := by
    have he := actual_origin_fn_local_log_lambda_jets_in_axial_frame (M k) (M (k+1))
      (q k) (q (k+1)) (r k) (r (k+1)) (hFin k) (hFin (k+1)) (hDifferent k)
      (hP k) (hP (k+1)) (hU k) (hU (k+1))
    simpa only [v,add_sub_cancel_right,lVar,X] using he
  have hTurn (k : Fin 3) :
      w (k + rotation) = actualOriginCoorientedCrossingRate ε (X k) (X (k+1)) := by
    simp only [w,add_sub_cancel_right]
  obtain ⟨J,hJ,hPole,hRow⟩ := actual_origin_fn_exists_contact_cusp_jets_of_local_rows
    v w ε rotation M q r hFin hP hU hVariation hTurn hLx hRx
    (by change X 0 < 0; rw [hRead 0]; exact hNeg)
    (by change X 1 ≠ 0; rw [hRead 1]; exact hNonzero 1)
    (by change 0 < X 2; rw [hRead 2]; exact hPos)
  refine ⟨v,w,J,n,d,?_,?_,hRow,?_⟩
  · intro k
    rw [hJ]
    exact hVerts k
  · exact fun k => (hPole k).trans (hRead k)
  · intro k
    rw [hJ]
    exact hVariation k

end WP.V5.Brownian.BC.FiniteForestGeometry
