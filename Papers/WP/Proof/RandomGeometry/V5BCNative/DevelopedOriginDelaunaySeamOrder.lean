import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunayAngles

/-! The two adjacent three-site points are in the strict geometric
order implied by the original Delaunay inequality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot SideDevelopment OpeningHead
open WP.V5.Local WP.V5.Local.Representation

private theorem reversal_coord_form (c : ℝ) (z : ℍ) :
    (reversal c • z).re = -Real.exp (-c)*z.re/(z.re^2+z.im^2) ∧
      (reversal c • z).im = Real.exp (-c)*z.im/(z.re^2+z.im^2) := by
  have he : reversalSL c = diagonal (-c)*oldOpeningOriginFrame := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [reversalSL,diagonal,oldOpeningOriginFrame,
      Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,
      Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,neg_div,Real.exp_neg]
  rw [reversal,mk_smul,he,mul_smul,diagonal_smul,
    UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im,
    (root_origin_turn_form z).1,(root_origin_turn_form z).2.1]
  constructor <;> ring

/-- The original arclength reversal acts by inversion in the actual seam frame. -/
theorem actual_side_reversal_coordinates (c : ℝ) (z : ℍ) :
    (reversal c • z).re = -Real.exp (-c)*z.re/(z.re^2+z.im^2) ∧
    (reversal c • z).im = Real.exp (-c)*z.im/(z.re^2+z.im^2) :=
  reversal_coord_form c z

private theorem reversal_inv_eq_self (c : ℝ) : (reversal c)⁻¹ = reversal c := by
  apply psl_eq_of_agree_two _ _ (sidePoint 2 0) (sidePoint 2 1)
    (fun h => zero_ne_one (sidePoint_injective 2 h))
  all_goals
    apply MulAction.injective (reversal c)
    change reversal c • ((reversal c)⁻¹ • sidePoint 2 _) =
      reversal c • (reversal c • sidePoint 2 _)
    rw [smul_inv_smul,reversal_smul,reversal_smul,sub_sub_cancel]

/-- The sewn side reversal is its own inverse on the same atlas frame. -/
theorem actual_side_reversal_inv_eq_self (c : ℝ) : (reversal c)⁻¹ = reversal c :=
  reversal_inv_eq_self c

/-- The two adjacent actual cubic centers, read in the parent seam frame,
lie on the same comparison semicircle in strict order. The child lower
bound on its angle sum is the literal Delaunay input from the tree. -/
theorem actual_adjacent_cubic_origin_seam_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (z y : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (hy : y.re = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.cos ef.2 ∧
      y.im = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.sin ef.2) :
    let D := R.geometry.atlas.chart v * sideFrame j
    let L := D⁻¹ • (R.geometry.atlas.chart v • z)
    let M := D⁻¹ • (R.geometry.atlas.chart w • y)
    let ρ := Real.exp (-vertexCentre (.inl t.val) v j)
    L.re^2+L.im^2 = ρ^2 ∧ M.re^2+M.im^2 = ρ^2 ∧ M.re < L.re := by
  intro D L M ρ
  let c := vertexCentre (.inl t.val) v j
  let d := vertexCentre (.inl t.val) w k
  let θ := cubicSeamOppositeAngle ab j
  let φ := cubicSeamOppositeAngle ef k
  let W := (sideFrame k)⁻¹ • y
  let τ := Real.exp (-d)
  have hL : L = (sideFrame j)⁻¹ • z := by
    change ((R.geometry.atlas.chart v * sideFrame j)⁻¹) •
      (R.geometry.atlas.chart v • z) = _
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hChange : M = reversal (c+d) • W := by
    have hChart := chart_step R.geometry.atlas v w j k hSide
    change R.geometry.atlas.chart w =
      R.geometry.atlas.chart v * developingStep j k (c+d) at hChart
    have hTransition : D⁻¹ * R.geometry.atlas.chart w = reversal (c+d) * (sideFrame k)⁻¹ := by
      rw [hChart,developingStep,seamMap]
      dsimp only [D]
      simp only [mul_inv_rev,inv_inv,reversal_inv_eq_self]
      group
    change D⁻¹ • (R.geometry.atlas.chart w • y) = reversal (c+d) • ((sideFrame k)⁻¹ • y)
    rw [←mul_smul,hTransition,mul_smul]
  have hA := actual_cubic_origin_point_in_seam_frame t v ab hV z hz.1 hz.2 j
  change ((sideFrame j)⁻¹ • z).re = ρ*Real.cos θ ∧ ((sideFrame j)⁻¹ • z).im =
    ρ*Real.sin θ at hA
  rw [←hL] at hA
  have hB := actual_cubic_origin_point_in_seam_frame t w ef hW y hy.1 hy.2 k
  change W.re = τ*Real.cos φ ∧ W.im = τ*Real.sin φ at hB
  have hSq₁ : L.re^2+L.im^2 = ρ^2 := by
    rw [hA.1,hA.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hSq₂ : W.re^2+W.im^2 = τ^2 := by
    rw [hB.1,hB.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hExp : Real.exp (-(c+d)) = ρ*τ := by
    rw [neg_add,Real.exp_add]
  have hMC (s : ℍ) := reversal_coord_form (c+d) s
  have hCoord : M.re = -ρ*Real.cos φ ∧ M.im = ρ*Real.sin φ := by
    rw [hChange,(hMC W).1,(hMC W).2,hExp,hSq₂,hB.1,hB.2]
    have hT : τ ≠ 0 := (Real.exp_pos (-d)).ne'
    constructor <;> field_simp [hT]
  have hSqM : M.re^2+M.im^2 = ρ^2 := by
    rw [hCoord.1,hCoord.2,mul_pow,mul_pow,neg_sq,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hAngle (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
      (h : vertexAngles (.inl t.val) v = some ab) (i : Fin 3) :
      0 < cubicSeamOppositeAngle ab i := by
    obtain ⟨ha,hb,hc⟩ := vertexAngles_positive (.inl t.val) t.property v ab h
    fin_cases i <;> simp [cubicSeamOppositeAngle] <;> linarith only [ha,hb,hc]
  have hθ : 0 < θ := hAngle v ab hV j
  have hφ : 0 < φ := hAngle w ef hW k
  have hD : θ+φ < Real.pi := actual_adjacent_cubic_opposite_angles_sum_lt_pi t v w ab ef
    hV hW j k hSide
  have hCos : -Real.cos φ < Real.cos θ := by
    rw [←Real.cos_pi_sub φ]
    exact Real.strictAntiOn_cos
      ⟨hθ.le,by linarith only [hD,hφ]⟩
      ⟨by linarith only [hD,hθ],by linarith only [hφ]⟩ (by linarith only [hD])
  refine ⟨hSq₁,hSqM,?_⟩
  rw [hCoord.1,hA.1,neg_mul]
  simpa only [mul_neg] using mul_lt_mul_of_pos_left hCos (Real.exp_pos (-c))

end WP.V5.Brownian.BC
