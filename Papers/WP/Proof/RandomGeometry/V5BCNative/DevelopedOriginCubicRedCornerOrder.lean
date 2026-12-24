import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenOrdinaryRedOccurrence
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicSitesExact

/-! The two original red arcs adjoining a lifted cubic corner have the
order given by the actual oriented atlas triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

theorem originPole_eq_I_of_lower_zero (M : SL(2,ℝ)) (h : M 1 0 = 0) :
    originKleinPole M = Complex.I := by
  rw [originKleinPole_eq_actual_ideal_point]
  apply (kleinAction_I_iff_lower_zero M⁻¹).mpr
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  change -(M 1 0) = 0
  rw [h,neg_zero]

theorem originPole_abscissa_of_lower_ne (M : SL(2,ℝ)) (h : M 1 0 ≠ 0) :
    (originKleinPole M).re/(1-(originKleinPole M).im) = -(M 1 1/M 1 0) := by
  let a := M 1 0
  let b := M 1 1
  let D := a^2+b^2
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  change (-2*a*b/D)/(1-(b^2-a^2)/D) = -(b/a)
  have hDen : 1-(b^2-a^2)/D = 2*a^2/D := by
    field_simp [hD.ne']
    dsimp only [D]
    ring
  rw [hDen]
  field_simp [h,hD.ne']

theorem smaller_abscissa_of_ideal_corner_order (A B : SL(2,ℝ))
    (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (h : 0 < orient Complex.I (originKleinPole A) (originKleinPole B)) :
    -(A 1 1/A 1 0) < -(B 1 1/B 1 0) := by
  let u := originKleinPole A
  let v := originKleinPole B
  have h₀ : 0 < 1-u.im := by
    have hs : u.im = ((A 1 1)^2-(A 1 0)^2)/((A 1 0)^2+(A 1 1)^2) := rfl
    have hp : 0 < (A 1 0)^2 := sq_pos_of_ne_zero hA
    have hD := add_pos_of_pos_of_nonneg hp (sq_nonneg (A 1 1))
    rw [hs,sub_pos,div_lt_iff₀ hD,one_mul]
    linarith only [hp]
  have h₁ : 0 < 1-v.im := by
    have hs : v.im = ((B 1 1)^2-(B 1 0)^2)/((B 1 0)^2+(B 1 1)^2) := rfl
    have hp : 0 < (B 1 0)^2 := sq_pos_of_ne_zero hB
    have hD := add_pos_of_pos_of_nonneg hp (sq_nonneg (B 1 1))
    rw [hs,sub_pos,div_lt_iff₀ hD,one_mul]
    linarith only [hp]
  rw [←originPole_abscissa_of_lower_ne A hA,←originPole_abscissa_of_lower_ne B hB]
  change u.re/(1-u.im) < v.re/(1-v.im)
  rw [div_lt_div_iff₀ h₀ h₁]
  change 0 < orient Complex.I u v at h
  simp only [orient,cross,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,sub_zero] at h
  linarith only [h]

/-- At a cubic vertex, the root lift belonging to its chosen original
ideal corner sees side j on its left and side j+2 on its right. The
two inequalities apply to the entire ordinary edge, including a leaf. -/
theorem actual_finite_cubic_corner_two_red_sides_in_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab) (d : R.cusps.lift.group) (j : Fin 3) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let A := finiteOriginKleinDualCenter t R (v,d)
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∃ (y : ℍ) (a δ : Δ), A = klein y ∧ originKleinPole (M a) = G j ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I ∧
      S • y ∈ frontier (originHeightCell Δ P) ∧
      ∀ (w : Vertex (.inl t.val)) (k : Fin 3) (z : ℍ),
        klein z ∈ segment ℝ A (finiteOriginKleinDualCenter t R (w,d)) →
        ((AdjacentSides (.inl t.val) v j w k ∨ AdjacentSides (.inl t.val) w k v j) →
          S • z ∈ frontier (originHeightCell Δ P) ∧ (S • z).re ≤ (S • y).re) ∧
        ((AdjacentSides (.inl t.val) v (j+2) w k ∨ AdjacentSides (.inl t.val) w k v (j+2)) →
          S • z ∈ frontier (originHeightCell Δ P) ∧ (S • y).re ≤ (S • z).re) := by
  intro Δ P i C M A G
  obtain ⟨η,s,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  change ∀ z : ℍ, (P⁻¹*(η:SL(2,ℝ))*C) • z = s +ᵥ z at hShift
  obtain ⟨a,ha⟩ := actual_finite_klein_decorated_corner_has_site t R v d j (.inr (by simp [hv]))
  obtain ⟨b,hb⟩ := actual_finite_klein_decorated_corner_has_site t R v d (j+1) (.inr (by simp [hv]))
  obtain ⟨c,hc⟩ := actual_finite_klein_decorated_corner_has_site t R v d (j+2) (.inr (by simp [hv]))
  change originKleinPole (M a) = G j at ha
  change originKleinPole (M b) = G (j+1) at hb
  change originKleinPole (M c) = G (j+2) at hc
  let D (e : Δ) := η*e⁻¹
  let lift (e : Δ) := P⁻¹*(D e:SL(2,ℝ))
  let S := lift a
  let σ (e : Δ) := D e*(D a)⁻¹
  let N (e : Δ) := inFrame P (σ e:SL(2,ℝ))
  let F := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hRe (e : Δ) (z : ℍ) : (lift e • z).im = (M e • z).im := by
    change ((P⁻¹*(D e:SL(2,ℝ))) • z).im = _
    have h := hShift (M e • z)
    rw [←mul_smul] at h
    have hAct : P⁻¹*(η:SL(2,ℝ))*C*M e = P⁻¹*(D e:SL(2,ℝ)) := by
      simp only [M,D,Subgroup.coe_mul,Subgroup.coe_inv]
      group
    rw [hAct] at h
    rw [h,UpperHalfPlane.vadd_im]
  have hFrameN (e : Δ) : N e*S = lift e := by
    simp only [N,σ,S,lift,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hI (e : Δ) : kleinAction F (originKleinPole (M e)) = originKleinPole (N e) := by
    have hPole := (originKleinPole_eq_of_scaled_height (M e) (lift e) one_pos
      (fun z => congrArg (1/·) (hRe e z))).1
    rw [hPole,←originKleinPole_precompose,←hFrameN e]
    rw [mul_assoc,mul_inv_cancel,mul_one]
  have hNa : N a = 1 := by simp [N,σ,inFrame]
  have hInf : kleinAction F (G j) = Complex.I := by
    rw [←ha,hI,hNa,originKleinPole_eq_actual_ideal_point,inv_one,map_one]
    exact kleinAction_one_closed (by norm_num [mem_closedBall,dist_zero_right])
  have hB : kleinAction F (G (j+1)) = originKleinPole (N b) := by rw [←hb,hI]
  have hC : kleinAction F (G (j+2)) = originKleinPole (N c) := by rw [←hc,hI]
  have hOrd := (kleinAction_orient_sign_closed F (G j) (G (j+1)) (G (j+2))
    (finiteOriginKleinTileCorner_norm t R (v,d) j).le
    (finiteOriginKleinTileCorner_norm t R (v,d) (j+1)).le
    (finiteOriginKleinTileCorner_norm t R (v,d) (j+2)).le).1
  have hOrd' : 0 < orient Complex.I (originKleinPole (N b)) (originKleinPole (N c)) := by
    have hD : F.val.det = 1 := S.det_coe
    simp only [hD,one_pow,one_mul,hInf,hB,hC] at hOrd
    exact hOrd.mpr (finiteOriginKleinTileCorner_orient_pos t R (v,d) j)
  have hbN : N b 1 0 ≠ 0 := by
    intro he
    have h := hOrd'
    rw [originPole_eq_I_of_lower_zero _ he,orient] at h
    simp [cross] at h
  have hcN : N c 1 0 ≠ 0 := by
    intro he
    have h := hOrd'
    rw [originPole_eq_I_of_lower_zero _ he,orient] at h
    simp [cross] at h
  have hHeight (e : Δ) (z : ℍ) : (N e • (S • z)).im = (M e • z).im := by
    rw [←mul_smul,hFrameN]
    exact hRe e z
  have hAct (z : ℍ) (hMax : ∀ e : Δ, (M e • z).im ≤ (M a • z).im) :
      S • z ∈ originHeightCell Δ P := by
    intro γ
    let e := (η⁻¹*(γ*D a))⁻¹
    have hE : γ = σ e := by dsimp only [e,σ,D]; group
    change (inFrame P (γ:SL(2,ℝ)) • (S • z)).im ≤ (S • z).im
    rw [hE,show inFrame P (σ e:SL(2,ℝ)) = N e from rfl,hHeight, hRe a]
    exact hMax e
  obtain ⟨y,h,hyR,hyI,hh,hMax,hSites⟩ := actual_finite_cubic_exactly_three_site_poles t R hN v ab hv d
  let Y := ((d:SL(2,ℝ))*finiteOriginKleinChart t R v) • y
  let U := S • Y
  have hYA := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
  simp only [hv] at hYA
  obtain ⟨y',hy'R,hy'I,hy'⟩ := hYA
  have hY : A = klein Y := by
    have he : y' = y := UpperHalfPlane.ext (Complex.ext (hy'R.trans hyR.symm) (hy'I.trans hyI.symm))
    rwa [he] at hy'
  have hEq (e : Δ) (m : Fin 3) (he : originKleinPole (M e) = G m) :
      1/(M e • Y).im = h := (hSites e).mpr ⟨m,he⟩
  have haY := hEq a j ha
  have hTie (e : Δ) (m : Fin 3) (he : originKleinPole (M e) = G m) :
      (N e • U).im = U.im := by
    change (N e • (S • Y)).im = (lift a • Y).im
    rw [hHeight,hRe]
    exact inv_injective (by simpa only [one_div] using (hEq e m he).trans haY.symm)
  have hMax' (e : Δ) : (M e • Y).im ≤ (M a • Y).im := by
    have he := hMax e
    rw [←haY] at he
    by_contra! h'
    exact he.not_gt (one_div_lt_one_div_of_lt (UpperHalfPlane.im_pos _) h')
  have hFront (e : Δ) (he : N e 1 0 ≠ 0) (z : ℍ)
      (ht : (M e • z).im = (M a • z).im)
      (hMax : ∀ f : Δ, (M f • z).im ≤ (M a • z).im) :
      S • z ∈ frontier (originHeightCell Δ P) := by
    refine (finiteOrigin_actual_red_frontier_iff_deck_tie t R (S • z)).mpr ⟨hAct z hMax,σ e,he,?_⟩
    change (N e • (S • z)).im = (lift a • z).im
    rw [hHeight,hRe,ht]
  refine ⟨Y,a,D a,hY,ha,hInf,(finiteOrigin_actual_red_frontier_iff_deck_tie t R U).mpr
    ⟨hAct Y hMax',σ b,hbN,hTie b (j+1) hb⟩,?_⟩
  intro w k z hz
  have hSideTie (m : Fin 3) (e f : Δ)
      (he : originKleinPole (M e) = G m) (hf : originKleinPole (M f) = G (m+1))
      (hAdj : AdjacentSides (.inl t.val) v m w k ∨ AdjacentSides (.inl t.val) w k v m) :
      (M e • z).im = (M f • z).im ∧ ∀ g : Δ, (M g • z).im ≤ (M e • z).im := by
    rcases hAdj with h | h
    · exact (actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w m k h d z e f he hf).mp hz
    · let H := finiteOriginKleinTileCorner t R (w,d)
      have hS := actual_finite_klein_seam_corners R.geometry.atlas w v k m h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      have hF : originKleinPole (M f) = H k := hf.trans hS.1.symm
      have hE : originKleinPole (M e) = H (k+1) := he.trans hS.2.1.symm
      have hz' : klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (w,d)) A := by
        rwa [segment_symm]
      have h' := (actual_finite_ordinary_seam_dual_eq_voronoi t R hN w v k m h d z f e hF hE).mp hz'
      exact ⟨h'.1.symm,fun g => (h'.2 g).trans_eq h'.1⟩
  have hCirc := actual_origin_red_two_circles_cross_in_pole_order (N b) (N c) hbN hcN
    (smaller_abscissa_of_ideal_corner_order (N b) (N c) hbN hcN hOrd')
    U (hTie b (j+1) hb) (hTie c (j+2) hc)
  have hQ (hMax : ∀ f : Δ, (M f • z).im ≤ (M a • z).im) (e : Δ) :
      (N e • (S • z)).im ≤ (S • z).im := by
    rw [hHeight,hRe]
    exact hMax e
  have hQ' (e : Δ) (he : (M e • z).im = (M a • z).im) :
      (N e • (S • z)).im = (S • z).im := by rw [hHeight,hRe,he]
  constructor
  · intro hJ
    obtain ⟨ht,hMax⟩ := hSideTie j a b ha hb hJ
    exact ⟨hFront b hbN z ht.symm hMax,hCirc.1 (S • z) (hQ' b ht.symm) (hQ hMax c)⟩
  · intro hJ
    have hCycle : j+2+1 = j := by fin_cases j <;> decide
    obtain ⟨ht,hMax⟩ := hSideTie (j+2) c a hc (by rwa [hCycle]) hJ
    have he (f : Δ) : (M f • z).im ≤ (M a • z).im := (hMax f).trans_eq ht
    exact ⟨hFront c hcN z ht he,hCirc.2 (S • z) (hQ' c ht) (hQ he b)⟩

end WP.V5.Brownian.BC
