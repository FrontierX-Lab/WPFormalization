import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinOrdinary

/-! The exact lift of one adjacent cubic center lies strictly beyond
the third-corner comparison of its neighbor. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath CanonicalGraftAtlas RootForestEdges RootForestGeometry SideDevelopment
open StarPrefixCarrier WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- The two adjacent actual cubic centers, read in the parent seam frame,
lie on the same comparison semicircle in strict order. The child lower
bound on its angle sum is the literal Delaunay input from the tree. -/
theorem actual_graft_cubic_origin_seam_order (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v w : GraftVertex g) (ab ef : ℝ × ℝ)
    (hV : graftAngles g v = some ab)
    (hW : graftAngles g w = some ef) (j k : Fin 3)
    (hD : cubicSeamOppositeAngle ab j + cubicSeamOppositeAngle ef k < Real.pi)
    (hSide : graftPaired g v j w k) (z y : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (hy : y.re = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.cos ef.2 ∧
      y.im = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.sin ef.2) :
    let D := (canonicalGraftAtlas g).chart v * sideFrame j
    let L := D⁻¹ • ((canonicalGraftAtlas g).chart v • z)
    let M := D⁻¹ • ((canonicalGraftAtlas g).chart w • y)
    let ρ := Real.exp (-graftCentre g v j)
    L.re^2+L.im^2 = ρ^2 ∧ M.re^2+M.im^2 = ρ^2 ∧ M.re < L.re := by
  intro D L M ρ
  let c := graftCentre g v j
  let d := graftCentre g w k
  let θ := cubicSeamOppositeAngle ab j
  let φ := cubicSeamOppositeAngle ef k
  let W := (sideFrame k)⁻¹ • y
  let τ := Real.exp (-d)
  have hL : L = (sideFrame j)⁻¹ • z := by
    change (((canonicalGraftAtlas g).chart v * sideFrame j)⁻¹) •
      ((canonicalGraftAtlas g).chart v • z) = _
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hChange : M = reversal (c+d) • W := by
    have hChart := graftChart_pair_transition g hSide
    have hTransition : D⁻¹ * (canonicalGraftAtlas g).chart w = reversal (c+d) * (sideFrame k)⁻¹ := by
      rw [hChart]
      dsimp only [D,c,d]
      group
    change D⁻¹ • ((canonicalGraftAtlas g).chart w • y) = reversal (c+d) • ((sideFrame k)⁻¹ • y)
    rw [←mul_smul,hTransition,mul_smul]
  have hA := actual_graft_cubic_center_in_seam g hP hC v ab hV z hz.1 hz.2 j
  change ((sideFrame j)⁻¹ • z).re = ρ*Real.cos θ ∧ ((sideFrame j)⁻¹ • z).im =
    ρ*Real.sin θ at hA
  rw [←hL] at hA
  have hB := actual_graft_cubic_center_in_seam g hP hC w ef hW y hy.1 hy.2 k
  change W.re = τ*Real.cos φ ∧ W.im = τ*Real.sin φ at hB
  have hSq₁ : L.re^2+L.im^2 = ρ^2 := by
    rw [hA.1,hA.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hSq₂ : W.re^2+W.im^2 = τ^2 := by
    rw [hB.1,hB.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hExp : Real.exp (-(c+d)) = ρ*τ := by
    rw [neg_add,Real.exp_add]
  have hMC (s : ℍ) := actual_side_reversal_coordinates (c+d) s
  have hCoord : M.re = -ρ*Real.cos φ ∧ M.im = ρ*Real.sin φ := by
    rw [hChange,(hMC W).1,(hMC W).2,hExp,hSq₂,hB.1,hB.2]
    have hT : τ ≠ 0 := (Real.exp_pos (-d)).ne'
    constructor <;> field_simp [hT]
  have hSqM : M.re^2+M.im^2 = ρ^2 := by
    rw [hCoord.1,hCoord.2,mul_pow,mul_pow,neg_sq,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hAngle (v : GraftVertex g) (ab : ℝ × ℝ)
      (h : graftAngles g v = some ab) (i : Fin 3) :
      0 < cubicSeamOppositeAngle ab i := by
    obtain ⟨ha,hb,hc⟩ := graftAngles_positive g hP hC v ab h
    fin_cases i <;> simp [cubicSeamOppositeAngle] <;> linarith only [ha,hb,hc]
  have hθ : 0 < θ := hAngle v ab hV j
  have hφ : 0 < φ := hAngle w ef hW k
  change θ+φ < Real.pi at hD
  have hCos : -Real.cos φ < Real.cos θ := by
    rw [←Real.cos_pi_sub φ]
    exact Real.strictAntiOn_cos
      ⟨hθ.le,by linarith only [hD,hφ]⟩
      ⟨by linarith only [hD,hθ],by linarith only [hφ]⟩ (by linarith only [hD])
  refine ⟨hSq₁,hSqM,?_⟩
  rw [hCoord.1,hA.1,neg_mul]
  simpa only [mul_neg] using mul_lt_mul_of_pos_left hCos (Real.exp_pos (-c))

/-- The common seam site has strictly smaller reciprocal height than the
opposite site at its true adjacent cubic center. -/
theorem graftCubic_adjacent_third_site_higher (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v w : GraftVertex g) (ab ef : ℝ × ℝ)
    (hV : graftAngles g v = some ab) (hW : graftAngles g w = some ef) (j k : Fin 3)
    (hD : cubicSeamOppositeAngle ab j + cubicSeamOppositeAngle ef k < Real.pi)
    (hPair : graftPaired g v j w k) (z y : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (hy : y.re = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.cos ef.2 ∧
      y.im = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.sin ef.2)
    (hHeight : ∀ i : Fin 3, graftCornerInverseHeight g v i z = graftCornerInverseHeight g v 2 z) :
    let D := canonicalGraftAtlas g
    let Z := (D.chart v)⁻¹ • (D.chart w • y)
    graftCornerInverseHeight g v j Z < graftCornerInverseHeight g v (j+2) Z := by
  intro D Z
  let P := D.chart v
  let F := P * sideFrame j
  let u := F⁻¹ • (P • z)
  let q := F⁻¹ • (D.chart w • y)
  let L := graftLambdas g v
  let H := cubicOriginHeight L (j+2)
  have hL := graftLambdas_positive g hP hC v
  have hH : 0 < H := cubicOriginHeight_positive hL _
  have hU : sideFrame j • u = z := by
    change sideFrame j • ((P*sideFrame j)⁻¹ • (P • z)) = _
    rw [mul_inv_rev,mul_smul,inv_smul_smul,smul_inv_smul]
  have hQ : sideFrame j • q = Z := by
    change sideFrame j • ((P*sideFrame j)⁻¹ • (D.chart w • y)) = _
    rw [mul_inv_rev,mul_smul,smul_inv_smul]
  have hEq := (hHeight j).trans (hHeight (j+2)).symm
  rw [←hU] at hEq
  change cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • (sideFrame j • u)).im =
    H / ((cubicOriginFrame (j+2))⁻¹ • (sideFrame j • u)).im at hEq
  have hRat := cubicOriginHeight_relative_seam_ratios L j u
  rw [hRat.1,hRat.2] at hEq
  have hEqual : cubicOriginHeight L j = H*((u.re-1)^2+u.im^2) :=
    mul_right_cancel₀ u.im_pos.ne' ((div_eq_div_iff u.im_pos.ne' u.im_pos.ne').mp hEq)
  have hOrder := actual_graft_cubic_origin_seam_order g hP hC v w ab ef hV hW j k hD hPair z y hz hy
  change u.re^2+u.im^2 = _ ∧ q.re^2+q.im^2 = _ ∧ q.re < u.re at hOrder
  have hBetter : (u.re-1)^2+u.im^2 < (q.re-1)^2+q.im^2 := by
    nlinarith only [hOrder.1,hOrder.2.1,hOrder.2.2]
  rw [←hQ]
  change cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • (sideFrame j • q)).im <
    H / ((cubicOriginFrame (j+2))⁻¹ • (sideFrame j • q)).im
  have hRQ := cubicOriginHeight_relative_seam_ratios L j q
  rw [hRQ.1,hRQ.2,hEqual]
  exact (div_lt_div_iff_of_pos_right q.im_pos).mpr (mul_lt_mul_of_pos_left hBetter hH)

/-- The original cubic decoration gives its affine support plane at the
actual equilevel point after any choice of lift. -/
theorem graftOriginKleinPlane_cubic (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v : GraftVertex g) (ab : ℝ × ℝ) (h : graftAngles g v = some ab) (B : SL(2, ℝ)) :
    let p := Real.sin ab.1 / Real.sin (ab.1 + ab.2)
    ∃ z : ℍ, z.re = p * Real.cos ab.2 ∧ z.im = p * Real.sin ab.2 ∧
      let H := graftCornerInverseHeight g v 2 z
      0 < H ∧ graftOriginKleinPlane g v B = originKleinSupportPlane (B • z) H := by
  obtain ⟨z,hzR,hzI,hZ⟩ := exists_actual_graft_cubic_center g hP hC v ab h
  have hv : ¬graftLeaf g v := by
    rw [graftLeaf_iff_angles_none,h]
    simp
  have hPos : 0 < graftCornerInverseHeight g v 2 z := div_pos
    (cubicOriginHeight_positive (graftLambdas_positive g hP hC v) 2) (UpperHalfPlane.im_pos _)
  refine ⟨z,hzR,hzI,hPos,?_⟩
  exact graftOriginKleinPlane_eq_support g hP hC v hv B _ _ hPos
    (fun i => by rw [inv_smul_smul]; exact hZ i)

/-- The actual second plane is strictly above the first plane at the
first cubic's opposite corner. -/
theorem graftKleinCubicPair_third_strict (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) (d : Deck (canonicalGraftGroup g)) (ab ef : ℝ × ℝ)
    (hV : graftAngles g v = some ab) (hW : graftAngles g w = some ef)
    (hD : cubicSeamOppositeAngle ab j + cubicSeamOppositeAngle ef k < Real.pi) :
    let S := graftKleinChart g (v,d)
    let T := graftKleinChart g (w,d)
    let r := graftKleinCorner S (j+2)
    graftOriginKleinPlane g v S r < graftOriginKleinPlane g w T r := by
  intro S T r
  obtain ⟨z,hzR,hzI,hZ⟩ := exists_actual_graft_cubic_center g hP hC v ab hV
  obtain ⟨y,hyR,hyI,hY,hPlane⟩ := graftOriginKleinPlane_cubic g hP hC w ef hW T
  let H := graftCornerInverseHeight g w 2 y
  let Z : ℍ := T • y
  change graftOriginKleinPlane g w T = originKleinSupportPlane Z H at hPlane
  let D := canonicalGraftAtlas g
  have hLift : S⁻¹ • Z = (D.chart v)⁻¹ • (D.chart w • y) := by
    change S⁻¹ • (T • y) = _
    rw [←mk_smul,←mk_smul,QuotientGroup.mk_inv,show S = graftKleinChart g (v,d) from rfl,
      show T = graftKleinChart g (w,d) from rfl,graftKleinChart_mk,graftKleinChart_mk,
      mul_inv_rev,mul_smul,mul_smul,inv_smul_smul]
  have hV' : ¬graftLeaf g v := by
    rw [graftLeaf_iff_angles_none,hV]
    simp
  have hPos (i : Fin 3) : 0 < graftOriginKleinWeight g v S i := by
    classical
    have hm : ¬(i = 2 ∧ graftLeaf g v) := fun h => hV' h.2
    rw [graftOriginKleinWeight,ite_eq_right hm]
    exact div_pos (originKleinDecoration_pos _)
      (cubicOriginHeight_positive (graftLambdas_positive g hP hC v) i)
  have hAt := graftCubic_adjacent_third_site_higher g hP hC v w ab ef hV hW j k hD h z y
    ⟨hzR,hzI⟩ ⟨hyR,hyI⟩ hZ
  change graftCornerInverseHeight g v j ((D.chart v)⁻¹ • (D.chart w • y)) <
    graftCornerInverseHeight g v (j+2) ((D.chart v)⁻¹ • (D.chart w • y)) at hAt
  rw [←hLift] at hAt
  have hSame : graftOriginKleinWeight g v S j =
      originKleinSupportPlane Z H (graftKleinCorner S j) := by
    have hCorner := (graftKleinAtlas_pair_corners g h d).1
    have hW := (graftKleinAtlas_pair_weights g hP hC h d).1
    change graftKleinCorner S j = graftKleinCorner T (k+1) at hCorner
    rw [hCorner,←hPlane,graftOriginKleinPlane_eval]
    exact hW
  have hEq := graftOriginKleinCorner_plane_value g hP hC v S j (Or.inr hV') Z H
  rw [←hSame] at hEq
  have hRel : graftCornerInverseHeight g v j (S⁻¹ • Z) = H := by
    have hh : graftOriginKleinWeight g v S j * 1 =
        graftOriginKleinWeight g v S j * (graftCornerInverseHeight g v j (S⁻¹ • Z)/H) := by
      rwa [mul_one]
    exact (div_eq_iff (show H ≠ 0 from hY.ne')).mp
      (mul_left_cancel₀ (hPos j).ne' hh).symm |>.trans (one_mul H)
  rw [hRel] at hAt
  have hTest := graftOriginKleinCorner_plane_value g hP hC v S (j+2) (Or.inr hV') Z H
  have hCoeff : 1 < graftCornerInverseHeight g v (j+2) (S⁻¹ • Z)/H := by
    apply (lt_div_iff₀ (show 0 < H from hY)).mpr
    simpa only [one_mul] using hAt
  change graftOriginKleinPlane g v S (graftKleinCorner S (j+2)) <
    graftOriginKleinPlane g w T (graftKleinCorner S (j+2))
  rw [graftOriginKleinPlane_eval,hPlane,hTest]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hCoeff (hPos (j+2))

end WP.V5.Brownian.BC.GraftDeterministic
