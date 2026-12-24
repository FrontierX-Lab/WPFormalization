import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualCenters
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunaySeamOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.SideAngles
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! The normalized Klein coordinate of an actual midpoint on a cut side. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry VertexRoot SideDevelopment CyclicReroot
open WP.V5.Local WP.V5.Local.Representation

private theorem cubic_nonobtuse_opposite_cos_nonneg (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab)
    (j : Fin 3) (hHalf : NonobtuseHalf (.inl t.val) v j) :
    0 ≤ Real.cos (cubicSeamOppositeAngle ab j) := by
  have hA := vertexAngles_positive (.inl t.val) t.property v ab hV
  have hPos : ab ∈ positiveAngleTriangle := hA
  have hNonobtuse := (actual_NonobtuseHalf_head _ _ ab hV j).mp hHalf
  have hUpper : cubicSeamOppositeAngle ab j ≤ Real.pi / 2 := by
    fin_cases j
    · have h := (headNonobtuse_incoming_iff ab hPos).mp hNonobtuse
      change Real.pi - (ab.1+ab.2) ≤ Real.pi/2
      linarith [h]
    · exact (headNonobtuse_left_iff ab hPos).mp hNonobtuse
    · exact (headNonobtuse_right_iff ab hPos).mp hNonobtuse
  have hLower : 0 ≤ cubicSeamOppositeAngle ab j := by
    obtain ⟨ha, hb, hc⟩ := hA
    fin_cases j <;> simp [cubicSeamOppositeAngle] <;> linarith only [ha, hb, hc]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hUpper⟩

private theorem horizontal_segment_at_zero {p q z : ℂ} (hp : 0 ≤ p.re) (hq : q.re ≤ 0)
    (hz : z.re = 0) (hi : p.im = z.im) (hj : q.im = z.im) : z ∈ segment ℝ p q := by
  by_cases hEq : p.re = q.re
  · have h := Complex.ext (by linarith : z.re = p.re) hi.symm
    rw [h]
    exact left_mem_segment ℝ p q
  · have hD : 0 < p.re-q.re := sub_pos.mpr (lt_of_le_of_ne (hq.trans hp) (Ne.symm hEq))
    refine ⟨-q.re/(p.re-q.re),p.re/(p.re-q.re),
      div_nonneg (neg_nonneg.mpr hq) hD.le,div_nonneg hp hD.le,?_,?_⟩
    · rw [←add_div]
      convert div_self hD.ne' using 1 <;> ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hz]
        field_simp [hD.ne']
        ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hi, hj]
        field_simp [hD.ne']
        ring

private theorem klein_semicircle_coordinates (u : ℍ) (ρ : ℝ)
    (h : u.re^2+u.im^2 = ρ^2) :
    (klein u).re = 2*u.re/(ρ^2+1) ∧ (klein u).im = (ρ^2-1)/(ρ^2+1) := by
  change 2*u.re/(u.re^2+u.im^2+1) = _ ∧ (u.re^2+u.im^2-1)/(u.re^2+u.im^2+1) = _
  rw [h]
  exact ⟨rfl,rfl⟩

private theorem klein_norm_le_one_of_closedDisk {q : ℂ} (hq : q ∈ closedBall (0 : ℂ) 1) :
    ‖q‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hq

private theorem klein_closedDisk_of_norm_le_one {q : ℂ} (hq : ‖q‖ ≤ 1) :
    q ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hq

private theorem reversalSL_klein_semicircle (c d : ℝ) (q : ℂ) (hq : ‖q‖ ≤ 1)
    (hSign : 0 ≤ q.re) (hIm : q.im = (Real.exp (-d)^2-1)/(Real.exp (-d)^2+1)) :
    let z := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (reversalSL (c+d))) q
    z.re ≤ 0 ∧ z.im = (Real.exp (-c)^2-1)/(Real.exp (-c)^2+1) := by
  intro z
  let A := Real.exp (-(c+d)/2)
  let B := Real.exp ((c+d)/2)
  let ρ := Real.exp (-c)
  let τ := Real.exp (-d)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (reversalSL (c+d))
  have hAB : A*B = 1 := by
    dsimp only [A,B]
    rw [← Real.exp_add, show -(c+d)/2+(c+d)/2=0 by ring, Real.exp_zero]
  have hA : A^2 = ρ*τ := by
    dsimp only [A,ρ,τ]
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hB : B*(ρ*τ) = A := by
    rw [←hA, pow_two, ←mul_assoc, mul_comm B A, hAB, one_mul]
  have hRatio : A^2 = ρ^2*(B^2*τ^2) := by
    rw [show ρ^2*(B^2*τ^2)=(B*(ρ*τ))^2 by ring,hB]
  have h00 : g 0 0 = 0 := rfl
  have h01 : g 0 1 = -A := rfl
  have h10 : g 1 0 = B := rfl
  have h11 : g 1 1 = 0 := rfl
  have hD : kleinActionDenom g q = A^2*(1-q.im)+B^2*(1+q.im) := by
    simp only [kleinActionDenom,h00,h01,h10,h11]
    ring
  have hR : (kleinActionNumer g q).re = -(2*A*B*q.re) := by
    simp only [kleinActionNumer,h00,h01,h10,h11]
    ring
  have hI : (kleinActionNumer g q).im = A^2*(1-q.im)-B^2*(1+q.im) := by
    simp only [kleinActionNumer,h00,h01,h10,h11]
    ring
  have hPos : 0 < kleinActionDenom g q := kleinActionDenom_pos_closed g q hq
  change (kleinAction g q).re ≤ 0 ∧ (kleinAction g q).im = (ρ^2-1)/(ρ^2+1)
  rw [kleinAction,fractionalAffine]
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,hR,hI,hAB]
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hPos.le) (neg_nonpos.mpr (by positivity))
  · rw [←div_eq_inv_mul, div_eq_div_iff hPos.ne' (by positivity : ρ^2+1 ≠ 0)]
    rw [hD,hRatio]
    change q.im = (τ^2-1)/(τ^2+1) at hIm
    rw [hIm]
    field_simp
    ring

private theorem sideFrameSL_zero_klein_at_one :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (sideFrameSL 0)) 1 = Complex.I := by
  have hG (i j : Fin 2) : Matrix.SpecialLinearGroup.mapGL ℝ (sideFrameSL 0) i j =
      sideFrameSL 0 i j := rfl
  apply Complex.ext <;>
    norm_num [sideFrameSL,kleinAction,fractionalAffine,kleinActionNumer,kleinActionDenom,hG]

private theorem actual_normalized_cut_dual_center (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hHalf : NonobtuseHalf (.inl t.val) v j)
    (hLeafSide : IsLeaf (.inl t.val) v → j = 0) (d : R.cusps.lift.group) :
    let B := ((d : SL(2,ℝ))*finiteOriginKleinChart t R v)*sideFrameSL j
    let c := vertexCentre (.inl t.val) v j
    let ρ := Real.exp (-c)
    ∃ p : ℂ, ‖p‖ ≤ 1 ∧ 0 ≤ p.re ∧ p.im = (ρ^2-1)/(ρ^2+1) ∧
      finiteOriginKleinDualCenter t R (v,d) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) p := by
  intro B c ρ
  let D := (d : SL(2,ℝ))*finiteOriginKleinChart t R v
  have hDual := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
  cases hv : vertexAngles (.inl t.val) v with
  | none =>
    have hj := hLeafSide hv
    have hc : c = 0 := by rw [show c = vertexCentre (.inl t.val) v j from rfl,hj,vertexCentre,hv]
    have hρ : ρ = 1 := by rw [show ρ = Real.exp (-c) from rfl,hc,neg_zero,Real.exp_zero]
    refine ⟨1, by simp, by simp, by norm_num [hρ], ?_⟩
    simp only [hv] at hDual
    change finiteOriginKleinDualCenter t R (v,d) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D*sideFrameSL j)) 1
    rw [hDual,slKleinAction_mul_closed _ _ (by simp),hj,sideFrameSL_zero_klein_at_one]
    rfl
  | some ab =>
    simp only [hv] at hDual
    obtain ⟨z,hRe,hIm,hZ⟩ := hDual
    let u := (sideFrameSL j)⁻¹ • z
    have huPSL : u = (sideFrame j)⁻¹ • z := by
      rw [show u = (sideFrameSL j)⁻¹ • z from rfl,← mk_smul,QuotientGroup.mk_inv]
      rfl
    have hC := actual_cubic_origin_point_in_seam_frame t v ab hv z hRe hIm j
    change ((sideFrame j)⁻¹ • z).re = ρ*Real.cos _ ∧ ((sideFrame j)⁻¹ • z).im = ρ*Real.sin _ at hC
    rw [←huPSL] at hC
    have hSq : u.re^2+u.im^2 = ρ^2 := by
      rw [hC.1,hC.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
    have hReU : 0 ≤ u.re := by
      rw [hC.1]
      exact mul_nonneg (Real.exp_pos _).le (cubic_nonobtuse_opposite_cos_nonneg t v ab hv j hHalf)
    obtain ⟨hKRe,hKIm⟩ := klein_semicircle_coordinates u ρ hSq
    refine ⟨klein u, (klein_norm_lt_one u).le, hKRe.symm ▸ (by positivity : 0 ≤ 2*u.re/(ρ^2+1)),
      hKIm, ?_⟩
    rw [hZ]
    change klein (D • z) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D*sideFrameSL j)) (klein u)
    rw [kleinAction_klein]
    change klein (D • z) = klein ((D*sideFrameSL j) • ((sideFrameSL j)⁻¹ • z))
    have hAct : (D*sideFrameSL j) • ((sideFrameSL j)⁻¹ • z) = D • z := by
      rw [mul_smul D (sideFrameSL j) ((sideFrameSL j)⁻¹ • z), smul_inv_smul]
    rw [hAct]

/-- The actual midpoint of an ordinary cut side belongs to the true Klein
segment between the two neighboring support centers. -/
theorem actual_cut_side_midpoint_mem_dual_segment (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k)
    (hv : NonobtuseHalf (.inl t.val) v j) (hw : NonobtuseHalf (.inl t.val) w k)
    (d : R.cusps.lift.group) :
    let B := (d : SL(2,ℝ))*finiteOriginKleinChart t R v
    let c := vertexCentre (.inl t.val) v j
    klein (B • sidePoint j c) ∈ segment ℝ
      (finiteOriginKleinDualCenter t R (v,d)) (finiteOriginKleinDualCenter t R (w,d)) := by
  intro B c
  let C := (d : SL(2,ℝ))*finiteOriginKleinChart t R w
  let D := B*sideFrameSL j
  let E := C*sideFrameSL k
  let e := vertexCentre (.inl t.val) w k
  let F := reversalSL (c+e)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ D
  let f := Matrix.SpecialLinearGroup.mapGL ℝ F
  let ρ := Real.exp (-c)
  let u := sidePoint 2 c
  let U := klein u
  obtain ⟨x,hx,hxSign,hxIm,hxRep⟩ := actual_normalized_cut_dual_center t R v j hv
    (actual_ordinary_parent_side_zero_of_leaf t v w j k hSide) d
  obtain ⟨y,hy,hySign,hyIm,hyRep⟩ := actual_normalized_cut_dual_center t R w k hw
    (fun _ => hSide.1) d
  have hTransition : (QuotientGroup.mk E : PSL2) = QuotientGroup.mk (D*F) := by
    change (QuotientGroup.mk (((d : SL(2,ℝ))*finiteOriginKleinChart t R w)*sideFrameSL k) : PSL2) =
      QuotientGroup.mk ((((d : SL(2,ℝ))*finiteOriginKleinChart t R v)*sideFrameSL j)*F)
    simp only [QuotientGroup.mk_mul, finiteOriginKleinChart_mk]
    change (QuotientGroup.mk (d : SL(2,ℝ)) : PSL2)*R.geometry.atlas.chart w*sideFrame k =
      QuotientGroup.mk (d : SL(2,ℝ))*R.geometry.atlas.chart v*sideFrame j*reversal (c+e)
    rw [chart_step _ _ _ _ _ hSide]
    change _ * (R.geometry.atlas.chart v * developingStep j k (c+e)) * sideFrame k = _
    simp only [developingStep, seamMap, mul_inv_rev, inv_inv, actual_side_reversal_inv_eq_self]
    group
  have hY : finiteOriginKleinDualCenter t R (w,d) = kleinAction g (kleinAction f y) := by
    change finiteOriginKleinDualCenter t R (w,d) = _
    rw [hyRep, slKleinAction_eq_of_mk_eq_closed E (D*F) hTransition
      (klein_closedDisk_of_norm_le_one hy), slKleinAction_mul_closed _ _ (klein_closedDisk_of_norm_le_one hy)]
  have hU : klein (B • sidePoint j c) = kleinAction g U := by
    change klein (B • sidePoint j c) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ D) (klein u)
    rw [kleinAction_klein]
    change klein (B • sidePoint j c) = klein ((B*sideFrameSL j) • u)
    congr 1
    rw [show (B*sideFrameSL j) • u = B • (sideFrameSL j • u) from mul_smul _ _ _]
    congr 1
    rw [← mk_smul (sideFrameSL j), show u = sidePoint 2 c from rfl]
    exact sideFrame_smul j c |>.symm
  have huSq : u.re^2+u.im^2 = ρ^2 := by
    change (0:ℝ)^2+Real.exp (-c)^2 = ρ^2
    ring
  obtain ⟨hURe,hUIm⟩ := klein_semicircle_coordinates u ρ huSq
  have hZero : U.re = 0 := by simpa only [show u.re = 0 from rfl, mul_zero, zero_div] using hURe
  obtain ⟨hyR,hyI⟩ := reversalSL_klein_semicircle c e y hy hySign hyIm
  have hyF := klein_norm_le_one_of_closedDisk
    (kleinAction_maps_closedDisk f (klein_closedDisk_of_norm_le_one hy))
  rw [hU,hxRep,hY]
  apply (kleinAction_mem_segment_iff g x (kleinAction f y) U hx hyF (klein_norm_lt_one u).le).mpr
  exact horizontal_segment_at_zero hxSign hyR hZero (hxIm.trans hUIm.symm) (hyI.trans hUIm.symm)

end WP.V5.Brownian.BC
