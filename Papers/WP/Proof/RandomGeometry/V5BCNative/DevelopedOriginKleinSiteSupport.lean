import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-! The reciprocal height of a physical origin horocycle is affine in
Beltrami–Klein coordinates after removing the common positive factor. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

private theorem originSite_lowerRow_square_pos (M : SL(2,ℝ)) :
    0 < (M 1 0)^2+(M 1 1)^2 := by
  by_contra! h
  have hc : M 1 0 = 0 := by nlinarith only [h,sq_nonneg (M 1 1)]
  have hd : M 1 1 = 0 := by nlinarith only [h,sq_nonneg (M 1 0)]
  have he := M.det_coe
  rw [Matrix.det_fin_two] at he
  change M 0 0*M 1 1-M 0 1*M 1 0 = 1 at he
  simp [hc,hd] at he

/-- The ideal point of the physical frame in the fixed Klein disk. -/
def originKleinPole (M : SL(2,ℝ)) : ℂ :=
  ⟨-2*M 1 0*M 1 1/((M 1 0)^2+(M 1 1)^2),
    ((M 1 1)^2-(M 1 0)^2)/((M 1 0)^2+(M 1 1)^2)⟩

/-- The reciprocal row scale attached to the physical horocycle. -/
def originKleinDecoration (M : SL(2,ℝ)) : ℝ :=
  2/((M 1 0)^2+(M 1 1)^2)

theorem originKleinDecoration_pos (M : SL(2,ℝ)) : 0 < originKleinDecoration M :=
  div_pos (by norm_num) (originSite_lowerRow_square_pos M)

theorem originKleinPole_norm (M : SL(2,ℝ)) : ‖originKleinPole M‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change ((-2*M 1 0*M 1 1/((M 1 0)^2+(M 1 1)^2))) *
      (-2*M 1 0*M 1 1/((M 1 0)^2+(M 1 1)^2)) +
    (((M 1 1)^2-(M 1 0)^2)/((M 1 0)^2+(M 1 1)^2)) *
      (((M 1 1)^2-(M 1 0)^2)/((M 1 0)^2+(M 1 1)^2)) = _
  field_simp [(originSite_lowerRow_square_pos M).ne']
  ring

/-- The affine height of the support plane for reciprocal level `h`
at the actual metric point `z`. -/
def originKleinSupportPlane (z : ℍ) (h : ℝ) (q : ℂ) : ℝ :=
  (kleinDenom z/z.im) * (1-(klein z*star q).re) / h

theorem originKleinSupportPlane_pos (z : ℍ) {h : ℝ} (hh : 0 < h) (q : ℂ)
    (hq : ‖q‖ ≤ 1) : 0 < originKleinSupportPlane z h q := by
  have hNorm : ‖klein z*star q‖ < 1 := by
    rw [norm_mul,Complex.star_def,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans_lt
      (by rw [mul_one]; exact klein_norm_lt_one z)
  exact div_pos (mul_pos (div_pos (kleinDenom_pos z) z.im_pos)
    (sub_pos.mpr ((Complex.re_le_norm _).trans_lt hNorm))) hh

/-- Exact conversion of the physical reciprocal height to the value of
its affine support function at an original ideal point. -/
theorem origin_horocycle_inverse_height_klein (M : SL(2,ℝ)) (z : ℍ) :
    1/(M • z).im =
      (kleinDenom z/z.im)*(1-(klein z*star (originKleinPole M)).re)/originKleinDecoration M := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ M
  change 1/(G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change 1/(|M.val.det| * z.im/Complex.normSq (UpperHalfPlane.denom G z)) = _
  rw [M.property,abs_one,one_mul,one_div_div]
  change Complex.normSq ((M 1 0:ℂ)*(z:ℂ)+(M 1 1:ℂ))/z.im = _
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,Complex.star_def]
  simp only [klein,originKleinPole,originKleinDecoration,Complex.conj_re,Complex.conj_im]
  field_simp [(originSite_lowerRow_square_pos M).ne',z.im_pos.ne',(kleinDenom_pos z).ne']
  dsimp only [kleinDenom]
  ring

/-- The actual all-deck comparison is equivalent to a support-plane
inequality for these physical decorated ideal points. -/
theorem originKleinDecoration_le_support_iff (M : SL(2,ℝ)) (z : ℍ)
    {h : ℝ} (hh : 0 < h) :
    originKleinDecoration M ≤ originKleinSupportPlane z h (originKleinPole M) ↔
      h ≤ 1/(M • z).im := by
  rw [originKleinSupportPlane,origin_horocycle_inverse_height_klein,
    le_div_iff₀ hh,le_div_iff₀ (originKleinDecoration_pos M),mul_comm h]

open WP.Geometry.HyperbolicMargulis in
/-- The actual original height cell is the all-deck supporting-face
inequality evaluated in the same physical Klein chart. -/
theorem originHeightCell_iff_klein_deck_support (Δ : Subgroup SL(2,ℝ))
    (A : SL(2,ℝ)) (z : ℍ) :
    z ∈ originHeightCell Δ A ↔ ∀ d : Δ,
      let M := inFrame A (d:SL(2,ℝ))
      originKleinDecoration M ≤ originKleinSupportPlane z (1/z.im) (originKleinPole M) := by
  have h := one_div_pos.mpr z.im_pos
  constructor
  · intro hz d
    exact (originKleinDecoration_le_support_iff _ z h).mpr
      (one_div_le_one_div_of_le ((inFrame A (d:SL(2,ℝ))) • z).im_pos (hz d))
  · intro hs d
    have he := (originKleinDecoration_le_support_iff _ z h).mp (hs d)
    change (inFrame A (d:SL(2,ℝ)) • z).im ≤ z.im
    by_contra! hBad
    exact he.not_gt (one_div_lt_one_div_of_lt z.im_pos hBad)

/-- The computed physical ideal point is the actual rational Klein
boundary action of the inverse cusp frame on infinity. -/
theorem originKleinPole_eq_actual_ideal_point (M : SL(2,ℝ)) :
    originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M⁻¹) Complex.I := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M⁻¹
  have h₀ : g 0 0 = M 1 1 := by
    change M⁻¹ 0 0 = _
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have h₁ : g 1 0 = -M 1 0 := by
    change M⁻¹ 1 0 = _
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have hD : kleinActionDenom g Complex.I = 2*((M 1 0)^2+(M 1 1)^2) := by
    simp only [kleinActionDenom,Complex.I_im,Complex.I_re,h₀,h₁]
    ring
  have hR : (kleinActionNumer g Complex.I).re = -4*M 1 0*M 1 1 := by
    simp only [kleinActionNumer,Complex.I_im,Complex.I_re,h₀,h₁]
    ring
  have hI : (kleinActionNumer g Complex.I).im = 2*((M 1 1)^2-(M 1 0)^2) := by
    simp only [kleinActionNumer,Complex.I_im,Complex.I_re,h₀,h₁]
    ring
  change originKleinPole M = kleinAction g Complex.I
  apply Complex.ext
  · simp only [originKleinPole,kleinAction,fractionalAffine,Complex.smul_re,smul_eq_mul,hD,hR]
    field_simp [(originSite_lowerRow_square_pos M).ne']
    ring
  · simp only [originKleinPole,kleinAction,fractionalAffine,Complex.smul_im,smul_eq_mul,hD,hI]
    field_simp [(originSite_lowerRow_square_pos M).ne']

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps in
open WP.Geometry.HyperbolicModel.Axial.AxisClassification in
/-- Original unit-cusp deck copies representing the same ideal point
give the same decoration there. The conclusion is independent of the
period representative chosen for the physical origin site. -/
theorem originKleinDeckDecoration_eq_of_same_pole
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (p : Δ) (hp : p ∈ primitiveParabolics Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1) (a b : Δ) :
    let M := A⁻¹*((a⁻¹:Δ):SL(2,ℝ))
    let N := A⁻¹*((b⁻¹:Δ):SL(2,ℝ))
    originKleinPole M = originKleinPole N → originKleinDecoration M = originKleinDecoration N := by
  intro M N h
  have he : M*N⁻¹ = inFrame A (((a⁻¹*b:Δ):SL(2,ℝ))) := by
    simp only [M,N,inFrame,Subgroup.coe_inv,Subgroup.coe_mul]
    group
  have hLow : inFrame A (((a⁻¹*b:Δ):SL(2,ℝ))) 1 0 = 0 := by
    rw [←he]
    apply (kleinAction_I_iff_lower_zero _).mp
    rw [originKleinPole_eq_actual_ideal_point M,originKleinPole_eq_actual_ideal_point N] at h
    have hp := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M)) h
    have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
    rw [←slKleinAction_mul_closed _ _ hI,←slKleinAction_mul_closed _ _ hI,mul_inv_cancel] at hp
    rw [←hp]
    simpa only [map_one] using (kleinAction_one_closed hI)
  obtain ⟨n,hn⟩ := upper_in_frame_is_power Δ A p (a⁻¹*b) hp hForm hLow
  have hTranslate (z : ℍ) : inFrame A (((p^n:Δ):SL(2,ℝ))) • z = (n:ℝ) +ᵥ z := by
    have h := framed_parabolic_zpow A p 1 hForm n z
    rw [mul_one] at h
    change (A⁻¹*((p^n:Δ):SL(2,ℝ))*A) • z = _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
  have hHeight : (M • UpperHalfPlane.I).im = (N • UpperHalfPlane.I).im := by
    rw [show M = (M*N⁻¹)*N by group,mul_smul,he,hn,hTranslate,UpperHalfPlane.vadd_im]
  let S := kleinDenom UpperHalfPlane.I/UpperHalfPlane.I.im
  have hS : 0 < S := div_pos (kleinDenom_pos _) (UpperHalfPlane.I.im_pos)
  have hQ : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein,kleinDenom,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have hRatio (B : SL(2,ℝ)) : 1/(B • UpperHalfPlane.I).im = S/originKleinDecoration B := by
    simpa only [hQ,zero_mul,Complex.zero_re,sub_zero,mul_one] using
      origin_horocycle_inverse_height_klein B UpperHalfPlane.I
  have hE : S/originKleinDecoration M = S/originKleinDecoration N := by
    rw [←hRatio M,←hRatio N,hHeight]
  have hW := (div_eq_div_iff (originKleinDecoration_pos M).ne'
    (originKleinDecoration_pos N).ne').mp hE
  exact (mul_left_cancel₀ hS.ne' hW).symm

/-- Equality of physical reciprocal heights up to a positive scale
identifies the exact ideal point and its decoration scale. -/
theorem originKleinPole_eq_of_scaled_height (M N : SL(2,ℝ)) {α : ℝ} (hα : 0 < α)
    (h : ∀ z : ℍ, α/(N • z).im = 1/(M • z).im) :
    originKleinPole M = originKleinPole N ∧
      originKleinDecoration N = α*originKleinDecoration M := by
  let w := originKleinDecoration M
  let v := originKleinDecoration N
  let p := originKleinPole M
  let q := originKleinPole N
  have hw : 0 < w := originKleinDecoration_pos M
  have hv : 0 < v := originKleinDecoration_pos N
  let S (z : ℍ) := kleinDenom z/z.im
  have hS (z : ℍ) : 0 < S z := div_pos (kleinDenom_pos z) z.im_pos
  have hEq (z : ℍ) : α*(S z*(1-(klein z*star q).re)/v) =
      S z*(1-(klein z*star p).re)/w := by
    have he := h z
    rw [show α/(N • z).im = α*(1/(N • z).im) by ring,
      origin_horocycle_inverse_height_klein N,origin_horocycle_inverse_height_klein M] at he
    exact he
  have hI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein,kleinDenom,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have hW : v = α*w := by
    have he := hEq UpperHalfPlane.I
    simp only [hI,zero_mul,Complex.zero_re,sub_zero,mul_one] at he
    rw [←mul_div_assoc] at he
    have hc := (div_eq_div_iff hv.ne' hw.ne').mp he
    have he' : S UpperHalfPlane.I * (α*w) = S UpperHalfPlane.I * v := by
      linear_combination hc
    exact (mul_left_cancel₀ (hS UpperHalfPlane.I).ne' he').symm
  have hRe (z : ℍ) : (klein z*star p).re = (klein z*star q).re := by
    have he := hEq z
    rw [hW] at he
    have hT : α*(S z*(1-(klein z*star q).re)/(α*w)) =
        S z*(1-(klein z*star q).re)/w := by
      field_simp [hα.ne',hw.ne']
    rw [hT] at he
    have hC := (div_eq_div_iff hw.ne' hw.ne').mp he
    have he' := mul_left_cancel₀ (hS z).ne' (mul_right_cancel₀ hw.ne' hC)
    linarith only [he']
  have hDiscriminate (u : ℂ) (hu : ‖u‖ < 1) :
      (u*star p).re = (u*star q).re := by
    let z : ℍ := ⟨inverseKlein u,inverseKlein_im_pos u hu⟩
    have hz : klein z = u := klein_inverseKlein u hu
    simpa only [hz] using hRe z
  refine ⟨Complex.ext ?_ ?_,hW⟩
  · let u : ℂ := ⟨1/2,0⟩
    have hu : ‖u‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [←Complex.normSq_eq_norm_sq]
      norm_num [u,Complex.normSq_apply])
    have he := hDiscriminate u hu
    simp only [u,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero] at he
    linarith only [he]
  · let u : ℂ := ⟨0,1/2⟩
    have hu : ‖u‖ < 1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [←Complex.normSq_eq_norm_sq]
      norm_num [u,Complex.normSq_apply])
    have he := hDiscriminate u hu
    simp only [u,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,zero_mul,zero_sub] at he
    linarith only [he]

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation in
/-- At every decorated corner of every original tile, its actual atlas
ideal vertex agrees with that of a genuine original origin deck site. -/
theorem actual_finite_origin_site_klein_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let B := R.geometry.atlas.chart v * cubicOriginFrame j
    ∃ (S : SL(2,ℝ)) (a : R.cusps.lift.group),
      let M := A⁻¹*((a⁻¹ : R.cusps.lift.group):SL(2,ℝ))
      (QuotientGroup.mk S:PSL2) = B ∧
        originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I ∧
        originKleinDecoration S⁻¹ = cubicOriginHeight L j * originKleinDecoration M := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro i A L B
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let Δ := R.cusps.lift.group
  obtain ⟨S,hS⟩ := QuotientGroup.mk_surjective B
  obtain ⟨γ,hRat⟩ := actual_finite_origin_site_in_deck_orbit t R v j hj
  let a := R.cusps.lift.equivalence.symm γ
  let M := A⁻¹*((a⁻¹ : Δ):SL(2,ℝ))
  let N := S⁻¹
  have hA : (QuotientGroup.mk (a:SL(2,ℝ)):PSL2) = (γ:PSL2) := by
    rw [R.cusps.lift.projects]
    exact congrArg Subtype.val (R.cusps.lift.equivalence.apply_symm_apply γ)
  have hM : (QuotientGroup.mk M:PSL2) = (QuotientGroup.mk A:PSL2)⁻¹*(γ:PSL2)⁻¹ := by
    change (QuotientGroup.mk (A⁻¹*(a:SL(2,ℝ))⁻¹):PSL2) = _
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,QuotientGroup.mk_inv,hA]
  have hN : (QuotientGroup.mk N:PSL2) = B⁻¹ := by
    change (QuotientGroup.mk S⁻¹:PSL2) = B⁻¹
    rw [QuotientGroup.mk_inv,hS]
  have hEq (u : ℍ) : cubicOriginHeight L j/(N • u).im = 1/(M • u).im := by
    have h := hRat u
    change cubicOriginHeight L j/(B⁻¹ • u).im =
      1/(((QuotientGroup.mk A:PSL2)⁻¹*(γ:PSL2)⁻¹) • u).im at h
    rw [←hM,←hN,mk_smul,mk_smul] at h
    exact h
  have hL (k : Fin 3) : 0 < L k :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hH : 0 < cubicOriginHeight L j := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  obtain ⟨hPole,hDec⟩ := originKleinPole_eq_of_scaled_height M N hH hEq
  refine ⟨S,a,hS,?_,hDec⟩
  rw [hPole,originKleinPole_eq_actual_ideal_point,show N⁻¹ = S from inv_inv S]

end WP.V5.Brownian.BC
