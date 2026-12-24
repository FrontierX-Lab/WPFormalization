import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCubicLambdas
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAnalyticMarkedRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicCoordinateIndex

/-! The actual cubic fan's unit cusp words give exactly the original two
intrinsic log ratios, in the original incoming model order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology ContDiff
open Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot FiniteForestCoding OriginLevelDictionary

set_option maxHeartbeats 950000 in
-- The actual transported unit cusp words are identified in the fixed original free alphabet.
/-- Matching a true physical cubic to its atlas lift turns its fixed cusp
trace ratios into the literal original shape coordinates, at every strict parameter. -/
theorem actual_finite_wp_cubic_fan_log_ratio_readout {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))
    (p : ActualOriginPositiveFanCell R.val.cusps i) (c : CubicIndex s)
    (g : R.val.cusps.lift.group) (r : Fin 3)
    (hMatch : ∀ k, finiteOriginKleinTileCorner ⟨⟨s, x⟩, hx⟩ R.val
        (actualCubicVertex ⟨s, x⟩ c,g) (k + r) =
      actualOriginQuotientFanVertex R.val.cusps i (.inl p) k)
    (j : Fin 3 → Fin (s.numLeaves + 2)) (d : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
      actualOriginQuotientFanVertex R.val.cusps i (.inl p) k)
    (y : Coordinates s) (hy : StrictAdmissible 0 s y)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) :
    let Z := bcFiniteForestLogLambdaRatios s y
    let w (k : Fin 3) := d k * actualFiniteShapePeripheralWord R.val (j k) * (d k)⁻¹
    let l (k : Fin 3) := actualFiniteShapeUnitLogLambda s Z (w (k - r)) (w (k + 1 - r))
    Z (actualFiniteCubicCoordinateEquiv s c) = (l 1-l 0,l 2-l 0) ∧
      (∀ k, 0 < actualOriginUnitLambdaSquareTrace
        (actualFiniteShapeRelativeWordSL s Z (w k))
        (actualFiniteShapeRelativeWordSL s Z (w (k + 1)))) := by
  intro Z w l
  let v := actualCubicVertex (⟨s, x⟩ : FiniteTree) c
  let v' := actualCubicVertex (⟨s, y⟩ : FiniteTree) c
  let o := Fin.last (s.numLeaves + 1)
  let E := actualFiniteShapeWordEquiv x R.val
  let q := E.symm (R.val.cusps.lift.equivalence g)
  let L := vertexLambdas (.inl (⟨s, y⟩ : FiniteTree)) v'
  let S := finiteOriginScale (⟨s, y⟩ : FiniteTree)
  have hv : ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v := by
    change vertexAngles _ v ≠ none
    rw [show vertexAngles (.inl ⟨s, x⟩) v = some (cubicAngles s x c) from
      actual_vertexAngles_cubic ⟨s, x⟩ c]
    exact Option.some_ne_none _
  obtain ⟨b,hb,hRead⟩ := actual_finite_shape_fixed_cubic_lambda_square_readout_with_poles hx R v hv
  let a (k : Fin 3) := b k * actualFiniteShapePeripheralWord R.val o * (b k)⁻¹
  have hq : R.val.cusps.lift.equivalence.symm (E q) = g := by
    simp only [q,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
  have hLift (k : Fin 3) : originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val o (q*b k) 1) =
      finiteOriginKleinTileCorner ⟨⟨s, x⟩, hx⟩ R.val (v,g) k := by
    let U := finiteOriginKleinChart ⟨⟨s, x⟩, hx⟩ R.val v
    let M := actualFiniteShapeUnitCuspAxialRow R.val o (b k) 1
    let K (A : SL(2, ℝ)) := Matrix.SpecialLinearGroup.mapGL ℝ A
    have hI : triangleKleinCorner k ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff,triangleKleinCorner_norm]
    rw [actual_finite_shape_unit_cusp_axial_row_deck]
    have he : actualFiniteShapeUnitCuspAxialRow R.val o (b k)
        ((g⁻¹ : R.val.cusps.lift.group) * (1 : SL(2, ℝ))) = M * (g : SL(2, ℝ))⁻¹ := by
      simp only [actualFiniteShapeUnitCuspAxialRow,Subgroup.coe_inv,mul_one,M]
    change R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val q) = g at hq
    rw [hq,he,originKleinPole_precompose,hb k]
    change kleinAction (K g.val) (kleinAction (K ((1 : SL(2, ℝ)) * U)) (triangleKleinCorner k)) = _
    rw [one_mul,←slKleinAction_mul_closed _ _ hI]
    rfl
  have hWord (k : Fin 3) : w k = q * a (k+r) * q⁻¹ := by
    have hEq := actual_finite_shape_translated_words_eq_of_shared_cusp hx R
      (j k) o (d k) (q*b (k+r)) ((hPole k).trans ((hLift (k+r)).trans (hMatch k)).symm)
    exact hEq.trans (by dsimp only [w,a]; group)
  have hModel : actualFiniteCommonShapeVertex x y v = v' := by
    simp [v,v',actualFiniteCommonShapeVertex,actualCubicVertex]
  have hSq (k : Fin 3) : actualOriginUnitLambdaSquareTrace
      (actualFiniteShapeRelativeWordSL s Z (a k))
      (actualFiniteShapeRelativeWordSL s Z (a (k+1))) = (S * L k / Real.sqrt 2)^2 := by
    have he := hRead y hy T k
    rwa [hModel] at he
  have hPos (k : Fin 3) : 0 < S * L k / Real.sqrt 2 :=
    div_pos (mul_pos (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩)
      (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy v' k)) (by positivity)
  have hReindex (k : Fin 3) : l k = actualFiniteShapeUnitLogLambda s Z (a k) (a (k+1)) := by
    change actualFiniteShapeUnitLogLambda s Z (w (k-r)) (w (k+1-r)) = _
    rw [hWord,hWord,sub_add_cancel,sub_add_cancel,actual_finite_shape_unit_log_lambda_conj]
  have hLog (k : Fin 3) : l k = Real.log (S / Real.sqrt 2) + Real.log (L k) := by
    rw [hReindex,actualFiniteShapeUnitLogLambda,hSq,Real.sqrt_sq (hPos k).le,
      mul_div_right_comm,Real.log_mul]
    · exact (div_pos (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩) (by positivity)).ne'
    · exact (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy v' k).ne'
  constructor
  · have hv' : vertexAngles (.inl ⟨s, y⟩) v' = some (cubicAngles s y c) :=
      actual_vertexAngles_cubic ⟨s, y⟩ c
    have hOpen : cubicAngles s y c ∈ actualBCTwoLeafOpenCell :=
      strict_cubicAngles_positive s 0 y hy c
    change bcAngleLogLambdaRatios (y (actualFiniteCubicCoordinateEquiv s c)) = _
    rw [←actual_finite_cubic_angles_coordinate s y c,
      actual_bc_vertex_log_lambda_ratios _ v' _ hv' hOpen,
      hLog 0,hLog 1,hLog 2]
    apply Prod.ext <;> dsimp only <;> ring
  · intro k
    rw [hWord,hWord]
    have he : k + 1 + r = k + r + 1 := by abel
    rw [he]
    have hMul (b₁ b₂ : FreeGroup (LeafIndex s)) :
        actualFiniteShapeRelativeWordSL s Z (b₁*b₂) =
          actualFiniteShapeRelativeWordSL s Z b₁ * actualFiniteShapeRelativeWordSL s Z b₂ :=
      by simp only [actualFiniteShapeRelativeWordSL,map_mul]
    have hInv (b₁ : FreeGroup (LeafIndex s)) : actualFiniteShapeRelativeWordSL s Z b₁⁻¹ =
        (actualFiniteShapeRelativeWordSL s Z b₁)⁻¹ := by
      simp only [actualFiniteShapeRelativeWordSL,map_inv]
    simp only [hMul,hInv]
    rw [actual_finite_wp_cusp_trace_projective_conj _ _ _ _ _ rfl rfl,hSq]
    exact sq_pos_of_pos (hPos (k + r))

end WP.V5.Brownian.BC.FiniteForestGeometry
