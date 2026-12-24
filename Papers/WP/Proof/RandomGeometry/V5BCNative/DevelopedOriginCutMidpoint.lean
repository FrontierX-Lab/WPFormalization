import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSignedDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteCutMidpoint

/-! The actual cubic comparison circle is exposed at the midpoint of an
original BC cut edge, using the registered signed midpoint equality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OriginCactusProposal CutMidpointProposal VertexRoot
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving.Joint

private theorem originHeightCell_of_same_projection_height
    (Δ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ)) {u v : ℍ} (hu : u ∈ originHeightCell Δ A)
    (hQ : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • u) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • v))
    (hY : u.im = v.im) : v ∈ originHeightCell Δ A := by
  obtain ⟨a,ha⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ (A • u) (A • v)).mp hQ
  have hV : v = inFrame A (a:SL(2,ℝ)) • u := by
    apply MulAction.injective A
    change A • v = A • ((A⁻¹*(a:SL(2,ℝ))*A) • u)
    rw [mul_smul,mul_smul,smul_inv_smul]
    exact ha.symm
  intro b
  have hMul : inFrame A ((b*a:Δ):SL(2,ℝ)) = inFrame A b * inFrame A a := by
    simp only [inFrame,Subgroup.coe_mul]
    group
  rw [hV,←mul_smul,←hMul,←hV]
  exact (hu (b*a)).trans_eq hY

theorem origin_cut_frame_re_on_axis (M : SL(2,ℝ)) (z : ℍ) (hM : M 1 0 ≠ 0)
    (hAxis : M 1 0*z.re+M 1 1 = 0) : (M • z).re = M 0 0/M 1 0 := by
  let U : ℂ := (M 0 0:ℂ)*(z:ℂ)+(M 0 1:ℂ)
  let V : ℂ := (M 1 0:ℂ)*(z:ℂ)+(M 1 1:ℂ)
  have hRe : V.re = 0 := by
    simpa only [V,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,UpperHalfPlane.coe_re] using hAxis
  have hIm : V.im = M 1 0*z.im := by
    simp only [V,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,UpperHalfPlane.coe_im]
  have hUI : U.im = M 0 0*z.im := by
    simp only [U,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,UpperHalfPlane.coe_im]
  change ((M • z:ℍ):ℂ).re = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (U/V).re = _
  rw [Complex.div_re,Complex.normSq_apply,hRe,hIm,hUI]
  field_simp [hM,z.im_pos.ne']
  ring

/-- At an actual cubic cut side, the two physical horocycle sites are
maximal at its decorated midpoint. The point is the vertex of an actual
red comparison semicircle of radius `sqrt 2 / L` in the original atlas. -/
theorem actual_cubic_cut_midpoint_on_red_circle
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (j k : Fin 3)
    (hCut : CutPair (.inl t.val) v j w k) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let P : PSL2 := QuotientGroup.mk A
    let Δ := R.cusps.lift.group
    let r := finiteOriginScale t.val * vertexLambdas (.inl t.val) v j / Real.sqrt 2
    let Z := R.geometry.atlas.chart v • sidePoint j (vertexCentre (.inl t.val) v j)
    ∃ (a b : Deck Γ) (m : Δ),
      let z := (P⁻¹*(a:PSL2)⁻¹) • Z
      let z' := (P⁻¹*(b:PSL2)⁻¹) • Z
      let M := inFrame A (m:SL(2,ℝ))
      z ∈ frontier (originHeightCell Δ A) ∧ z' ∈ frontier (originHeightCell Δ A) ∧
        |M 1 0| = r ∧ M 1 0*z.re+M 1 1 = 0 ∧ z.im = 1/r ∧ M • z = z' ∧
        z.im = z'.im ∧ (∀ n : ℤ, z'.re ≠ z.re+(n:ℝ)) ∧
        (∀ s : ℝ, s ≤ vertexCentre (.inl t.val) v j →
          let p := (P⁻¹*(a:PSL2)⁻¹) • (R.geometry.atlas.chart v • sidePoint j s)
          p.re = z.re ∧ p.im = z.im * Real.exp (vertexCentre (.inl t.val) v j-s) ∧
            p ∈ originHeightCell Δ A) ∧
        (∀ s : ℝ, vertexCentre (.inl t.val) v j ≤ s →
          let p := (P⁻¹*(b:PSL2)⁻¹) • (R.geometry.atlas.chart v • sidePoint j s)
          p.re = z'.re ∧ p.im = z'.im * Real.exp (s-vertexCentre (.inl t.val) v j) ∧
            p ∈ originHeightCell Δ A) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i A P Δ r Z
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let s₀ := vertexCentre (.inl t.val) v j
  let x := pieceMap (.inl t.val) R.geometry.regular.metric v (triangleSide j s₀)
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hp := atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i)
  have hForm := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  have hL : 0 < finiteOriginScale t.val * vertexLambdas (.inl t.val) v j :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v j)
  have hr : 0 < r := div_pos hL (Real.sqrt_pos.mpr (by norm_num))
  have hX : R.geometry.isometry x = projection Γ Z := R.geometry.onPieces v (triangleSide j s₀)
  have hCutLog : finiteSignedOriginDistance t.val R x = Real.log r :=
    WP.V5.Brownian.BC.Classical.published_finite_cut_midpoint t R v w j k hCut
  obtain ⟨g,hg⟩ := exists_originSectionRegion_lift Δ A p hp hForm Z
  let u := A⁻¹ • (g • Z)
  have huAct : A • u = g • Z := smul_inv_smul _ _
  have huCell : u ∈ originHeightCell Δ A := by
    intro d
    have hAct : inFrame A (d:SL(2,ℝ)) • u = A⁻¹ • (d • (A • u)) := by
      simp only [inFrame,mul_smul]
      rfl
    rw [hAct,huAct]
    exact hg.2.1 d
  have hXu : R.geometry.isometry x = projection Γ (P • u) := by
    rw [hX,show P = (QuotientGroup.mk A:PSL2) from rfl,mk_smul,huAct]
    change projection Γ Z = projection Γ (((g:Δ):SL(2,ℝ)) • Z)
    rw [←lift_action Γ R.cusps.lift g Z]
    exact (projection_smul Γ (R.cusps.lift.equivalence g) Z).symm
  have huHeight : u.im⁻¹ = r := by
    have hEq := actual_finiteSignedOriginDistance_eq_log_height t R x u huCell hXu
    rw [hCutLog] at hEq
    have h := congrArg Real.exp hEq
    rw [Real.exp_log hr,Real.exp_neg,Real.exp_log u.im_pos] at h
    exact h.symm
  obtain ⟨a,b,m,c,hM,hmRadius,hCenter,hSites⟩ :=
    actual_cubic_origin_side_comparison_radius t R v ab hV j
  let z := (P⁻¹*(a:PSL2)⁻¹) • Z
  let z' := (P⁻¹*(b:PSL2)⁻¹) • Z
  let Za (s : ℝ) := (P⁻¹*(a:PSL2)⁻¹) • (R.geometry.atlas.chart v • sidePoint j s)
  let Zb (s : ℝ) := (P⁻¹*(b:PSL2)⁻¹) • (R.geometry.atlas.chart v • sidePoint j s)
  let M := inFrame A (m:SL(2,ℝ))
  have hArc := hSites s₀
  have hzHeight : z.im⁻¹ = r := by
    simpa only [s₀,sub_self,Real.exp_zero,mul_one,one_div] using hArc.2.1
  have hz'Height : z'.im⁻¹ = r := by
    simpa only [s₀,sub_self,Real.exp_zero,mul_one,one_div] using hArc.2.2
  have hZProj : projection Γ (P • z) = R.geometry.isometry x := by
    change projection Γ (P • ((P⁻¹*(a:PSL2)⁻¹) • Z)) = _
    rw [mul_smul,smul_inv_smul,hX]
    exact projection_smul Γ a⁻¹ Z
  have hQ : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • u) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • z) := by
    apply (liftForward_bijective Γ R.cusps.lift).injective
    change projection Γ (A • u) = projection Γ (A • z)
    have hPSL := hXu.symm.trans hZProj.symm
    simpa only [show P = (QuotientGroup.mk A:PSL2) from rfl,mk_smul] using hPSL
  have hzCell := originHeightCell_of_same_projection_height Δ A huCell hQ
    (inv_injective (huHeight.trans hzHeight.symm))
  have hActOn (s : ℝ) : M • Za s = Zb s := by
    rw [←show (QuotientGroup.mk M:PSL2) • Za s = M • Za s from mk_smul _ _,hM]
    dsimp only [Za,Zb]
    rw [←mul_smul,show P⁻¹*(b:PSL2)⁻¹*(a:PSL2)*P*(P⁻¹*(a:PSL2)⁻¹) = P⁻¹*(b:PSL2)⁻¹ by group]
  have hAct : M • z = z' := hActOn s₀
  have hTie : (M • z).im = z.im := by
    rw [hAct]
    exact inv_injective (hz'Height.trans hzHeight.symm)
  have hm : M 1 0 ≠ 0 := by
    intro h
    rw [show |M 1 0| = 0 by rw [h,abs_zero]] at hmRadius
    exact hr.ne' hmRadius.symm
  have hzRed : z ∈ frontier (originHeightCell Δ A) := by
    rw [frontier_originHeightCell_eq_red_graph Δ A p hp hForm]
    exact (originRedHeight_eq_height_iff_nonstabilizing_tie Δ A p hp hForm hzCell).mpr ⟨m,hm,hTie⟩
  have hZx : z.re = c := hArc.1
  have hZheight : z.im = 1/r := by rw [one_div,←hzHeight,inv_inv]
  have hEqualHeight : z.im = z'.im := by rw [←hAct,hTie]
  have hOrbit : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • z) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • z') := by
    have he : A • z' = m • (A • z) := by
      rw [←hAct]
      change A • ((A⁻¹*(m:SL(2,ℝ))*A) • z) = _
      rw [mul_smul,mul_smul,smul_inv_smul]
      rfl
    rw [he,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul]
  have hz'Cell := originHeightCell_of_same_projection_height Δ A hzCell hOrbit hEqualHeight
  have hmInv : inFrame A ((m⁻¹:Δ):SL(2,ℝ)) = M⁻¹ := by
    simp only [M,inFrame,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hmInvNZ : inFrame A ((m⁻¹:Δ):SL(2,ℝ)) 1 0 ≠ 0 := by
    rw [hmInv,Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hm
  have h' : (inFrame A ((m⁻¹:Δ):SL(2,ℝ)) • z').im = z'.im := by
    rw [hmInv,←hAct,inv_smul_smul,hTie]
  have hz'Red : z' ∈ frontier (originHeightCell Δ A) := by
    rw [frontier_originHeightCell_eq_red_graph Δ A p hp hForm]
    exact (originRedHeight_eq_height_iff_nonstabilizing_tie Δ A p hp hForm hz'Cell).mpr
      ⟨m⁻¹,hmInvNZ,h'⟩
  have hAxis (s : ℝ) : M 1 0*(Za s).re+M 1 1 = 0 := by
    rw [show (Za s).re = c from (hSites s).1]
    exact hCenter
  have hDistinct (n : ℤ) : z'.re ≠ z.re+(n:ℝ) := by
    intro hRe
    have hPower (u : ℍ) : inFrame A (((p^n:Δ):SL(2,ℝ))) • u = (n:ℝ) +ᵥ u := by
      have h := framed_parabolic_zpow A p 1 hForm n u
      rw [mul_one] at h
      change (A⁻¹*((p^n:Δ):SL(2,ℝ))*A) • u = _
      rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
    have hY : (n:ℝ) +ᵥ z = z' := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · change ((n:ℝ) +ᵥ z).re = z'.re
        rw [UpperHalfPlane.vadd_re,add_comm,hRe]
      · change ((n:ℝ) +ᵥ z).im = z'.im
        rwa [UpperHalfPlane.vadd_im]
    have hA (d : Δ) : A • (inFrame A (d:SL(2,ℝ)) • z) = d • (A • z) := by
      change A • ((A⁻¹*(d:SL(2,ℝ))*A) • z) = (d:SL(2,ℝ)) • (A • z)
      rw [mul_smul,mul_smul,smul_inv_smul]
    have he : A • (inFrame A (m:SL(2,ℝ)) • z) = A • (inFrame A (((p^n:Δ):SL(2,ℝ))) • z) := by
      change A • (M • z) = _
      rw [hAct,hPower,hY]
    rw [hA,hA] at he
    have hG : m = p^n := IsCancelSMul.right_cancel m (p^n) (A • z) he
    let s := s₀+1
    have hHeight : (Zb s).im = (Za s).im := by
      rw [←hActOn s,show M = inFrame A (((p^n:Δ):SL(2,ℝ))) from
        congrArg (fun d : Δ => inFrame A (d:SL(2,ℝ))) hG,hPower,UpperHalfPlane.vadd_im]
    have hL : 1/(Za s).im = r*Real.exp (s-s₀) := (hSites s).2.1
    have hR : 1/(Zb s).im = r*Real.exp (s₀-s) := (hSites s).2.2
    have hE : Real.exp (s-s₀) = Real.exp (s₀-s) :=
      mul_left_cancel₀ hr.ne' (hL.symm.trans ((congrArg (fun y : ℝ => 1/y) hHeight.symm).trans hR))
    have hS := Real.exp_injective hE
    dsimp only [s] at hS
    linarith only [hS]
  refine ⟨a,b,m,hzRed,hz'Red,hmRadius,hAxis s₀,hZheight,hAct,hEqualHeight,hDistinct,?_,?_⟩
  · intro s hs
    let y := Za s
    have hS := hSites s
    have hRe : y.re = z.re := (show y.re = c from hS.1).trans hZx.symm
    have hYheight : y.im = z.im*Real.exp (s₀-s) := by
      have hI : y.im⁻¹ = r*Real.exp (s-s₀) := by simpa only [one_div] using hS.2.1
      rw [hZheight,one_div,←inv_inv y.im,hI,mul_inv_rev,←Real.exp_neg,neg_sub,mul_comm]
    refine ⟨hRe,hYheight,?_⟩
    apply (originHeightCell_mem_iff_redHeight Δ A p hp hForm y).mpr
    rw [hRe,←(originRedHeight_eq_height_iff_nonstabilizing_tie Δ A p hp hForm hzCell).mpr ⟨m,hm,hTie⟩,
      hYheight]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hs)) z.im_pos.le
  · intro s hs
    let y := Zb s
    have hS := hSites s
    have hRe : y.re = z'.re := by
      rw [show y = Zb s from rfl,←hActOn,←hAct]
      exact (origin_cut_frame_re_on_axis M (Za s) hm (hAxis s)).trans
        (origin_cut_frame_re_on_axis M (Za s₀) hm (hAxis s₀)).symm
    have hYheight : y.im = z'.im*Real.exp (s-s₀) := by
      have hI : y.im⁻¹ = r*Real.exp (s₀-s) := by simpa only [one_div] using hS.2.2
      rw [←hEqualHeight,hZheight,one_div,←inv_inv y.im,hI,mul_inv_rev,←Real.exp_neg,neg_sub,mul_comm]
    refine ⟨hRe,hYheight,?_⟩
    apply (originHeightCell_mem_iff_redHeight Δ A p hp hForm y).mpr
    rw [hRe,←(originRedHeight_eq_height_iff_nonstabilizing_tie Δ A p hp hForm hz'Cell).mpr
      ⟨m⁻¹,hmInvNZ,h'⟩,hYheight]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hs)) z'.im_pos.le

end WP.V5.Brownian.BC
