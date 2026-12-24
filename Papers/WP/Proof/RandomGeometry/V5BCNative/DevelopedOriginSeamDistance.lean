import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginTrivalentPoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Centres
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition

/-! On the actual developed atlas, the geometric distances from the
three-site point to the literal decorated seam midpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot SideDevelopment
open WP.V5.Local WP.V5.Local.Representation

private theorem origin_cosh_dist_side_two (z : ℍ) (s : ℝ)
    (hZ : Complex.normSq (z:ℂ) = Real.exp (-s)^2) :
    Real.cosh (dist z (sidePoint 2 s)) = Real.exp (-s)/z.im := by
  rw [UpperHalfPlane.cosh_dist']
  have hre : (sidePoint 2 s).re = 0 := rfl
  have him : (sidePoint 2 s).im = Real.exp (-s) := rfl
  rw [hre,him,sub_zero]
  change (z.re^2+z.im^2+Real.exp (-s)^2)/(2*z.im*Real.exp (-s)) = _
  have hNorm : Complex.normSq (z:ℂ) = z.re^2+z.im^2 := by
    rw [Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = _
    ring
  rw [hNorm] at hZ
  rw [hZ]
  field_simp [z.im_pos.ne',Real.exp_ne_zero]
  norm_num

/-- The angle of the decorated triangle opposite the actual oriented side. -/
def cubicSeamOppositeAngle (ab : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then Real.pi-(ab.1+ab.2) else if j = 1 then ab.1 else ab.2

/-- The position of an equilevel cubic center depends on the two
true lambda ratios and the original calibrated side centers. -/
theorem cubic_center_in_seam_frame (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (m : Fin 3 → ℝ) (hm : ∀ j, m j = sideCentre L j)
    (ab : ℝ × ℝ) (h₁ : 0 < ab.1) (h₂ : 0 < ab.2) (hSum : ab.1 + ab.2 < Real.pi)
    (hPort₁ : L 1 = L 0*(Real.sin ab.1 / Real.sin (ab.1+ab.2)))
    (hPort₂ : L 2 = L 0*(Real.sin ab.2 / Real.sin (ab.1+ab.2)))
    (z : ℍ)
    (hre : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2)
    (him : z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2) (j : Fin 3) :
    let θ := cubicSeamOppositeAngle ab j
    let ρ := Real.exp (-m j)
    let W := (sideFrame j)⁻¹ • z
    W.re = ρ*Real.cos θ ∧ W.im = ρ*Real.sin θ := by
  intro θ ρ W
  let u := Real.sin ab.1
  let w := Real.sin ab.2
  let s := Real.sin (ab.1+ab.2)
  let p := u/s
  let q := w/s
  have hu : 0 < u := Real.sin_pos_of_mem_Ioo ⟨h₁,by linarith only [h₂,hSum]⟩
  have hw : 0 < w := Real.sin_pos_of_mem_Ioo ⟨h₂,by linarith only [h₁,hSum]⟩
  have hs : 0 < s := Real.sin_pos_of_mem_Ioo ⟨add_pos h₁ h₂,hSum⟩
  have hp : 0 < p := div_pos hu hs
  have hq : 0 < q := div_pos hw hs
  have hRe : z.re = p*Real.cos ab.2 := hre
  have hIm : z.im = p*w := him
  have hX : z.re-1 = -(Real.cos ab.1*w)/s := by
    rw [hRe]
    have hs' : Real.sin (ab.1+ab.2) ≠ 0 := hs.ne'
    dsimp only [p,u,w,s]
    field_simp [hs']
    rw [Real.sin_add]
    ring
  have hNorm : Complex.normSq (z:ℂ) = z.re^2+z.im^2 := by
    rw [Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = _
    ring
  have hN0 : Complex.normSq (z:ℂ) = p^2 := by
    rw [hNorm,hRe,hIm]
    dsimp only [w]
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have h01 : (z.re-1)^2 + z.im^2 = q^2 := by
    rw [hX,hIm]
    calc
      _ = (Real.cos ab.1^2+u^2)*q^2 := by dsimp only [p,q]; ring
      _ = _ := by dsimp only [u]; rw [Real.cos_sq_add_sin_sq,one_mul]
  have hNum : Complex.normSq (z:ℂ)-2*z.re+1 = q^2 := by
    rw [hNorm]
    nlinarith only [h01]
  let z₀ := planeTriangleCycle z
  let z₁ := planeTriangleCycle z₀
  have hN1 : Complex.normSq (z₀:ℂ) = q^2/p^2 := by
    rw [planeTriangleCycle_normSq,hNum,hN0]
  have hI1 : z₀.im = z.im/p^2 := by
    rw [planeTriangleCycle_im,hN0]
  have hR1 : z₀.re = (p^2-z.re)/p^2 := by
    rw [planeTriangleCycle_re,hN0]
  have hI2 : z₁.im = z.im/q^2 := by
    rw [planeTriangleCycle_im,hI1,hN1]
    field_simp [hp.ne',hq.ne']
  have hR2 : z₁.re = (1-z.re)/q^2 := by
    rw [planeTriangleCycle_re,hN1,hR1]
    have he : q^2-p^2+2*z.re=1 := by
      rw [←hN0,←hNum]
      ring
    field_simp [hp.ne',hq.ne']
    nlinarith only [he]
  have hL₁ : L 1 = L 0*p := hPort₁
  have hL₂ : L 2 = L 0*q := hPort₂
  have hC (k : Fin 3) : Real.exp (-m k) = L (k+2)/L (k+1) := by
    rw [hm k,DecorationPath.sideCentre_logRatio_nonzero L (fun k => (hL k).ne'),
      neg_sub,←Real.log_div (hL _).ne' (hL _).ne',Real.exp_log (div_pos (hL _) (hL _))]
  have hC₀ : Real.exp (-m 0) = q/p := by
    rw [hC 0]
    change L 2/L 1 = _
    rw [hL₁,hL₂]
    field_simp [(hL 0).ne',hp.ne']
  have hC₁ : Real.exp (-m 1) = 1/q := by
    rw [hC 1]
    change L 0/L 2 = _
    rw [hL₂]
    field_simp [(hL 0).ne',hq.ne']
  have hC₂ : Real.exp (-m 2) = p := by
    rw [hC 2]
    change L 1/L 0 = _
    rw [hL₁]
    field_simp [(hL 0).ne']
  fin_cases j
  · have hFrame : (sideFrame (0:Fin 3))⁻¹ = QuotientGroup.mk triangleCycleMatrix := by
      have he : sideFrameSL (0:Fin 3) = triangleCycleMatrix⁻¹ := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [sideFrameSL,triangleCycleMatrix]
      rw [sideFrame,he,QuotientGroup.mk_inv,inv_inv]
    change ((sideFrame (0:Fin 3))⁻¹ • z).re =
        Real.exp (-m 0)*Real.cos (Real.pi-(ab.1+ab.2)) ∧
      ((sideFrame (0:Fin 3))⁻¹ • z).im =
        Real.exp (-m 0)*Real.sin (Real.pi-(ab.1+ab.2))
    rw [hFrame,mk_smul]
    change z₀.re = _ ∧ z₀.im = _
    rw [Real.cos_pi_sub,Real.sin_pi_sub,hC₀,hR1,hI1,hRe,hIm]
    have hSine : u = s*Real.cos ab.2 - Real.cos (ab.1+ab.2)*w := by
      have he := Real.sin_sub (ab.1+ab.2) ab.2
      rwa [add_sub_cancel_right] at he
    constructor
    · have he : p-Real.cos ab.2 = -q*Real.cos (ab.1+ab.2) := by
        dsimp only [p,q]
        field_simp [hs.ne']
        linarith only [hSine]
      calc
        _ = (p-Real.cos ab.2)/p := by field_simp [hp.ne']
        _ = _ := by rw [he]; ring
    · dsimp only [p,q]
      field_simp [hu.ne',hs.ne']
      rfl
  · have hFrame : (sideFrame (1:Fin 3))⁻¹ • z = z₁ := by
      apply MulAction.injective (sideFrame (1:Fin 3))
      change sideFrame (1:Fin 3) • ((sideFrame (1:Fin 3))⁻¹ • z) = sideFrame (1:Fin 3) • z₁
      rw [smul_inv_smul]
      exact (planeTriangleCycle_thrice z).symm
    change ((sideFrame (1:Fin 3))⁻¹ • z).re = Real.exp (-m 1)*Real.cos ab.1 ∧
      ((sideFrame (1:Fin 3))⁻¹ • z).im = Real.exp (-m 1)*Real.sin ab.1
    have hx : 1-z.re = Real.cos ab.1*q := by
      dsimp only [q]
      rw [show 1-z.re = -(z.re-1) by ring,hX]
      ring
    rw [hFrame,hC₁,hR2,hI2,hx,hIm]
    constructor
    · field_simp [hq.ne']
    · dsimp only [p,q]
      field_simp [hw.ne',hs.ne']
      rfl
  · change ((sideFrame (2:Fin 3))⁻¹ • z).re = Real.exp (-m 2)*Real.cos ab.2 ∧
      ((sideFrame (2:Fin 3))⁻¹ • z).im = Real.exp (-m 2)*Real.sin ab.2
    have he : sideFrame (2:Fin 3) = 1 := by simp [sideFrame,sideFrameSL]
    rw [he,inv_one,one_smul,hC₂]
    exact ⟨hre,him⟩

/-- The three-site point in each actual side frame has radius given
by its original side midpoint and argument the opposite angle. -/
theorem actual_cubic_origin_point_in_seam_frame (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (z : ℍ)
    (hre : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2)
    (him : z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2) (j : Fin 3) :
    let θ := cubicSeamOppositeAngle ab j
    let ρ := Real.exp (-vertexCentre (.inl t.val) v j)
    let W := (sideFrame j)⁻¹ • z
    W.re = ρ*Real.cos θ ∧ W.im = ρ*Real.sin θ := by
  let L := vertexLambdas (.inl t.val) v
  have hL := vertexLambdas_positive (.inl t.val) t.property v
  obtain ⟨h₁,h₂,hSum⟩ := vertexAngles_positive (.inl t.val) t.property v ab hV
  apply cubic_center_in_seam_frame L hL (vertexCentre (.inl t.val) v) _ ab h₁ h₂ hSum
    _ _ z hre him j
  · intro k
    simp only [vertexCentre,hV]
    rfl
  · simp [L,vertexLambdas,hV,mul_div_assoc]
  · simp [L,vertexLambdas,hV,mul_div_assoc]

/-- The three actual developed distances from any cubic equidistance
point to its original edge centers satisfy the hyperbolic right-triangle
identity in Budd–Curien Proposition 4. -/
theorem actual_cubic_origin_point_to_seam_cosh (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (z : ℍ)
    (hre : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2)
    (him : z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2) (j : Fin 3) :
    let D := R.geometry.atlas.chart v
    let c := vertexCentre (.inl t.val) v j
    let σ := if j = 0 then Real.sin (ab.1+ab.2)
      else if j = 1 then Real.sin ab.1 else Real.sin ab.2
    Real.cosh (dist (D • z) (D • sidePoint j c)) = 1/σ := by
  intro D c σ
  let θ := cubicSeamOppositeAngle ab j
  let ρ := Real.exp (-c)
  let W := (sideFrame j)⁻¹ • z
  have h := actual_cubic_origin_point_in_seam_frame t v ab hV z hre him j
  change W.re = ρ*Real.cos θ ∧ W.im = ρ*Real.sin θ at h
  have hN : Complex.normSq (W:ℂ) = ρ^2 := by
    rw [Complex.normSq_apply]
    change W.re*W.re+W.im*W.im = _
    rw [←pow_two,←pow_two,h.1,h.2,mul_pow,mul_pow,←mul_add,
      Real.cos_sq_add_sin_sq,mul_one]
  have hS : Real.sin θ = σ := by
    fin_cases j <;> simp [θ,σ,cubicSeamOppositeAngle,Real.sin_pi_sub]
  have hIso : dist W (sidePoint 2 c) = dist z (sidePoint j c) := by
    have he := (isometry_smul ℍ (sideFrame j)⁻¹).dist_eq z (sidePoint j c)
    rw [←sideFrame_smul j c,inv_smul_smul] at he
    exact he.trans (congrArg (dist z) (sideFrame_smul j c))
  have hσ : 0 < Real.sin θ := by
    exact pos_of_mul_pos_right (h.2 ▸ W.im_pos) (Real.exp_pos _).le
  rw [(isometry_smul ℍ D).dist_eq,←hIso,origin_cosh_dist_side_two W c hN]
  change ρ/W.im = 1/σ
  rw [h.2,←hS]
  field_simp [show ρ ≠ 0 from (Real.exp_pos (-c)).ne',hσ.ne']

private theorem angle_sin_lower_bound {ε θ : ℝ} (hε : 0 < ε) (h₁ : ε ≤ θ)
    (h₂ : ε ≤ Real.pi-θ) : (2/Real.pi)*ε ≤ Real.sin θ := by
  have hp : 0 ≤ 2/Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  by_cases h : θ ≤ Real.pi/2
  · exact (mul_le_mul_of_nonneg_left h₁ hp).trans (Real.mul_le_sin (hε.le.trans h₁) h)
  · rw [←Real.sin_pi_sub θ]
    exact (mul_le_mul_of_nonneg_left h₂ hp).trans
      (Real.mul_le_sin (hε.le.trans h₂) (by linarith only [le_of_not_ge h]))

/-- At any actual cubic, the length from the physical three-site point
to each decorated seam midpoint has the quantitative logarithmic bound
used for the spine estimate in Budd–Curien Proposition 39. -/
theorem actual_cubic_origin_point_to_seam_lt_log (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (z : ℍ)
    (hre : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2)
    (him : z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (ε : ℝ) (hε : 0 < ε) (hα : ε ≤ ab.1) (hβ : ε ≤ ab.2)
    (hγ : ε ≤ Real.pi-(ab.1+ab.2)) (j : Fin 3) :
    let D := R.geometry.atlas.chart v
    let c := vertexCentre (.inl t.val) v j
    dist (D • z) (D • sidePoint j c) < Real.log (Real.pi/ε) := by
  intro D c
  let θ := if j = 0 then ab.1+ab.2 else if j = 1 then ab.1 else ab.2
  have hθ : ε ≤ θ := by
    fin_cases j <;> simp [θ] <;> linarith only [hα,hβ,hε]
  have hθ' : ε ≤ Real.pi-θ := by
    fin_cases j <;> simp [θ] <;> linarith only [hα,hβ,hγ,hε]
  have hσ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo
    ⟨hε.trans_le hθ, by linarith only [hθ',hε]⟩
  let U := 2/Real.sin θ
  have hU : 1 ≤ U := (le_div_iff₀ hσ).mpr (by
    rw [one_mul]
    linarith only [Real.sin_le_one θ])
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  let d := dist (D • z) (D • sidePoint j c)
  have hC : Real.cosh d = 1/Real.sin θ := by
    have hh := actual_cubic_origin_point_to_seam_cosh t R v ab hV z hre him j
    fin_cases j <;> exact hh
  have hStrict : Real.cosh d < Real.cosh (Real.log U) := by
    rw [hC,Real.cosh_eq,Real.exp_neg,Real.exp_log hUpos,
      show 1/Real.sin θ = U/2 by dsimp only [U]; ring]
    linarith only [inv_pos.mpr hUpos]
  have hNear : d < Real.log U :=
    (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg (Real.log_nonneg hU)).mp hStrict
  apply hNear.trans_le (Real.log_le_log hUpos ?_)
  have hLower := angle_sin_lower_bound hε hθ hθ'
  have hMul := mul_le_mul_of_nonneg_right hLower Real.pi_pos.le
  rw [show (2/Real.pi)*ε*Real.pi = 2*ε by field_simp [Real.pi_pos.ne']] at hMul
  exact (div_le_div_iff₀ hσ hε).mpr (by simpa only [mul_comm (Real.sin θ) Real.pi] using hMul)

/-- Adjacent actual cubic three-site points have lifted separation
bounded by twice the seam estimate, using the same glued midpoint. -/
theorem actual_adjacent_cubic_origin_points_dist_lt_two_log (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (z y : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (hy : y.re = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.cos ef.2 ∧
      y.im = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.sin ef.2)
    (ε : ℝ) (hε : 0 < ε) (hab : ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (hef : ε ≤ ef.1 ∧ ε ≤ ef.2 ∧ ε ≤ Real.pi-(ef.1+ef.2)) :
    dist (R.geometry.atlas.chart v • z) (R.geometry.atlas.chart w • y) <
      2 * Real.log (Real.pi/ε) := by
  let a := vertexCentre (.inl t.val) v j
  let b := vertexCentre (.inl t.val) w k
  let M := R.geometry.atlas.chart v • sidePoint j a
  have hVlength := actual_cubic_origin_point_to_seam_lt_log t R v ab hV z hz.1 hz.2 ε hε
    hab.1 hab.2.1 hab.2.2 j
  have hWlength := actual_cubic_origin_point_to_seam_lt_log t R w ef hW y hy.1 hy.2 ε hε
    hef.1 hef.2.1 hef.2.2 k
  have hMid : M = R.geometry.atlas.chart w • sidePoint k b := by
    have h := R.geometry.atlas.edge_match v w j k a hSide
    change M = R.geometry.atlas.chart w • sidePoint k (a+b-a) at h
    rwa [add_sub_cancel_left] at h
  have hTriangle := dist_triangle (R.geometry.atlas.chart v • z) M (R.geometry.atlas.chart w • y)
  change dist (R.geometry.atlas.chart v • z) M < Real.log (Real.pi/ε) at hVlength
  change dist (R.geometry.atlas.chart w • y) (R.geometry.atlas.chart w • sidePoint k b) <
    Real.log (Real.pi/ε) at hWlength
  rw [←hMid,dist_comm] at hWlength
  linarith only [hTriangle,hVlength,hWlength]

end WP.V5.Brownian.BC
