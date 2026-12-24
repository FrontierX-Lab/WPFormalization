import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

/-! The original width-one period is the exact equivalence between root
lifts of a single actual origin corner. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Any two actual root lifts that send the same ideal corner to the origin
differ by one integer translation, uniformly on the entire upper half plane. -/
theorem actual_finite_root_lifts_same_corner_differ_by_period (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε : R.cusps.lift.group) (q : ℂ)
    (hQ : ‖q‖ = 1) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    ∃ n : ℤ, ∀ z : ℍ, S • z = (n:ℝ) +ᵥ (T • z) := by
  intro P S T hS hT
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let a := δ*ε⁻¹
  let N := inFrame P (a:SL(2,ℝ))
  have hST : N*T = S := by
    simp only [N,S,T,a,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hx : q ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hQ.le
  have hLow : N 1 0 = 0 := (kleinAction_I_iff_lower_zero N).mp (by
    calc
      _ = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N)
          (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q) := congrArg _ hT.symm
      _ = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (N*T)) q :=
        (slKleinAction_mul_closed _ _ hx).symm
      _ = Complex.I := by rw [hST,hS])
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  obtain ⟨n,hn⟩ := upper_in_frame_is_power Δ P p a hp hForm hLow
  refine ⟨n,fun z => ?_⟩
  rw [←hST,mul_smul]
  change (P⁻¹*((a:Δ):SL(2,ℝ))*P) • (T • z) = _
  rw [hn,mul_smul,mul_smul,Subgroup.coe_zpow,framed_parabolic_zpow P p 1 hForm,
    mul_one,inv_smul_smul]

/-- A red corner lift can be placed in the original width-one period by
an integer power of the same primitive origin deck translation. -/
theorem actual_finite_corner_red_lift_in_unit_period (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ : R.cusps.lift.group) (q : ℂ)
    (hQ : ‖q‖ = 1) (z : ℍ) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
    S • z ∈ frontier (originHeightCell Δ P) →
    ∃ ε : Δ, let T := P⁻¹*(ε:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I ∧
        (T • z).re ∈ Ico (0:ℝ) 1 ∧ T • z ∈ frontier (originHeightCell Δ P) := by
  intro Δ P S hS hRed
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let n : ℤ := -⌊(S • z).re⌋
  let ε := p^n*δ
  let N := inFrame P (((p^n:Δ):SL(2,ℝ)))
  let T := P⁻¹*(ε:SL(2,ℝ))
  have hNT : N*S = T := by
    simp only [N,S,T,ε,inFrame,Subgroup.coe_mul]
    group
  have hMove : T • z = (n:ℝ) +ᵥ (S • z) := by
    rw [←hNT,mul_smul]
    have he := framed_parabolic_zpow P p 1 hForm n (S • z)
    simp only [mul_one] at he
    dsimp only [N,inFrame]
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,he,inv_smul_smul]
  have hN : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N) Complex.I = Complex.I := by
    apply (kleinAction_I_iff_lower_zero N).mpr
    have h := signed_inFrame_zpow_in_cusp_frame P (p:SL(2,ℝ)) 1 one_ne_zero hForm n
    rw [←Subgroup.coe_zpow,mul_one] at h
    change N = unipotent (n:ℝ) ∨ N = -unipotent (n:ℝ) at h
    rcases h with h | h
    · exact (congrArg (fun A : SL(2,ℝ) => A 1 0) h).trans rfl
    · exact (congrArg (fun A : SL(2,ℝ) => A 1 0) h).trans (by change -(0:ℝ)=0; exact neg_zero)
  have hB : q ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hQ.le
  refine ⟨ε,?_,?_,?_⟩
  · change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I
    rw [←hNT,slKleinAction_mul_closed _ _ hB,hS,hN]
  · change (T • z).re ∈ Ico (0:ℝ) 1
    have hL := Int.floor_le (S • z).re
    have hU := Int.lt_floor_add_one (S • z).re
    rw [hMove,UpperHalfPlane.vadd_re]
    have h0 : 0 ≤ (n:ℝ)+(S • z).re := by
      dsimp only [n]
      push_cast
      linarith only [hL]
    have h1 : (n:ℝ)+(S • z).re < 1 := by
      dsimp only [n]
      push_cast
      linarith only [hU]
    exact ⟨h0,h1⟩
  · change T • z ∈ frontier (originHeightCell Δ P)
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hRed ⊢
    change (T • z).im = originRedHeight Δ P (T • z).re
    rw [hMove,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,add_comm,
      originRedHeight_int_periodic Δ P p hp hForm]
    exact hRed

/-- The original corner flag and the half-open unit period determine the
same point of the original root development uniquely. -/
theorem actual_finite_root_corner_lift_unique_in_unit_period (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε : R.cusps.lift.group) (q : ℂ)
    (hQ : ‖q‖ = 1) (z : ℍ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    (S • z).re ∈ Ico (0:ℝ) 1 → (T • z).re ∈ Ico (0:ℝ) 1 → S • z = T • z := by
  intro P S T hS hT hs ht
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ ε q hQ hS hT
  have h := congrArg UpperHalfPlane.re (hn z)
  change (S • z).re = ((n:ℝ) +ᵥ (T • z)).re at h
  rw [UpperHalfPlane.vadd_re] at h
  have hLow : (-1:ℝ) < (n:ℝ) := by linarith only [h,hs.1,ht.2]
  have hHigh : (n:ℝ) < 1 := by linarith only [h,hs.2,ht.1]
  have hLow' : (-1:ℤ) < n := by exact_mod_cast hLow
  have hHigh' : n < (1:ℤ) := by exact_mod_cast hHigh
  have h0 : n = 0 := by omega
  rw [hn,h0,Int.cast_zero,zero_vadd]

/-- The flag for an original SL frame taking the ideal infinity to itself
can be tested using only its heights at two fixed finite points. -/
theorem kleinAction_origin_fixed_iff_top_height_double (A : SL(2,ℝ)) :
    let z : ℍ := UpperHalfPlane.I
    let w : ℍ := ⟨⟨0,2⟩,by norm_num⟩
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I = Complex.I ↔
      (A • w).im = 2*(A • z).im := by
  intro z w
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let c := A 1 0
  let d := A 1 1
  have hDet : g.det.val = 1 := A.det_coe
  have hFormula (q : ℍ) : (A • q).im = q.im/((c*q.re+d)^2+(c*q.im)^2) := by
    change (g • q).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq,hDet,abs_one,one_mul]
    congr 1
    change Complex.normSq ((c:ℂ)*(q:ℂ)+d) = _
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hZ : (A • z).im = 1/(d^2+c^2) := by
    rw [hFormula]
    norm_num [z,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have hW : (A • w).im = 2/(d^2+(2*c)^2) := by
    rw [hFormula]
    change 2/((c*0+d)^2+(c*2)^2) = _
    rw [mul_zero,zero_add,mul_comm c]
  have hPos : 0 < d^2+c^2 := by
    have hp := originKleinDecoration_pos A
    change 0 < 2/(c^2+d^2) at hp
    by_contra! hn
    have hz : d^2+c^2 = 0 := le_antisymm hn (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [add_comm] at hz
    rw [hz,div_zero] at hp
    exact (lt_irrefl _) hp
  have hPos' : 0 < d^2+(2*c)^2 := by nlinarith only [hPos,sq_nonneg c]
  change _ ↔ _
  rw [kleinAction_I_iff_lower_zero,hW,hZ,←mul_div_assoc,mul_one]
  constructor
  · intro hc
    change c = 0 at hc
    rw [hc]
    norm_num
  · intro h
    have he := (div_eq_div_iff hPos'.ne' hPos.ne').mp h
    change c = 0
    nlinarith only [he]

end WP.V5.Brownian.BC
