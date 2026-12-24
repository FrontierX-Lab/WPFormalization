import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootCornerPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedPeriod

/-! A marked red occurrence uses the same actual root frame all along
its physical ordinary edge and at the actual cubic endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The actual root frame convention maps a marked original origin site
to infinity. Assigning any other original deck lift with the same pole
flag preserves the physical height of that site, by the true period. -/
theorem actual_finite_marked_root_site_height (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a δ : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M := C⁻¹*((a⁻¹:Δ):SL(2,ℝ))
    let S := P⁻¹*(δ:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole M) = Complex.I →
    ∀ z : ℍ, (S • z).im = (M • z).im := by
  intro Δ P i C M S hS
  obtain ⟨d,τ,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  change ∀ z : ℍ, (P⁻¹*(d:SL(2,ℝ))*C) • z = τ +ᵥ z at hShift
  let e := d*a⁻¹
  let T := P⁻¹*(e:SL(2,ℝ))
  have hEq : (P⁻¹*(d:SL(2,ℝ))*C)*M = T := by
    simp only [M,T,e,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hH (z : ℍ) : (T • z).im = (M • z).im := by
    have h := hShift (M • z)
    rw [←mul_smul,hEq] at h
    rw [h,UpperHalfPlane.vadd_im]
  have hP : originKleinPole M = originKleinPole T :=
    (originKleinPole_eq_of_scaled_height M T one_pos
      (fun z => congrArg (1/·) (hH z))).1
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (originKleinPole M) = Complex.I := by
    rw [hP,←originKleinPole_precompose,mul_inv_cancel,originKleinPole_eq_actual_ideal_point,inv_one,map_one]
    exact kleinAction_one_closed hI
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ e
    (originKleinPole M) (originKleinPole_norm M) hS hT
  intro z
  rw [hn z,UpperHalfPlane.vadd_im]
  exact hH z

/-- The two marked original lifts of a true all-deck tied locus lie on
the actual red circle obtained from their relative SL frame. These are
the same frames that read the endpoint turns. -/
theorem actual_finite_marked_root_pair_red_arc (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a b δ ε : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let N := T*S⁻¹
    originKleinPole (M a) ≠ originKleinPole (M b) →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole (M a)) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (originKleinPole (M b)) = Complex.I →
    N 1 0 ≠ 0 ∧ ∀ z : ℍ, (M a • z).im = (M b • z).im →
      (∀ e : Δ, (M e • z).im ≤ (M a • z).im) →
      S • z ∈ frontier (originHeightCell Δ P) ∧
        T • z ∈ frontier (originHeightCell Δ P) ∧
        (N • (S • z)).im = (S • z).im := by
  intro Δ P i C M S T N hNe hS hT
  let σ := ε*δ⁻¹
  have hN : N = inFrame P (σ:SL(2,ℝ)) := by
    simp only [N,T,S,inFrame,σ,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hA (z : ℍ) : N • (S • z) = T • z := by
    dsimp only [N]
    rw [mul_smul,inv_smul_smul]
  have hAS : N*S = T := by dsimp only [N]; group
  have hClosed (e : Δ) : originKleinPole (M e) ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm (M e)).le
  have hLow : N 1 0 ≠ 0 := by
    intro h
    have he := (kleinAction_I_iff_lower_zero N).mpr h
    have hTa : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (originKleinPole (M a)) = Complex.I := by
      rw [←hAS,slKleinAction_mul_closed _ _ (hClosed a),hS,he]
    exact hNe (kleinAction_injOn_closedDisk _ (hClosed a) (hClosed b) (hTa.trans hT.symm))
  refine ⟨hLow,fun z hTie hMax => ?_⟩
  have hA' : (S • z).im = (M a • z).im :=
    actual_finite_marked_root_site_height t R a δ hS z
  have hB' : (T • z).im = (M b • z).im :=
    actual_finite_marked_root_site_height t R b ε hT z
  have hHeight : (T • z).im = (S • z).im := hB'.trans (hTie.symm.trans hA'.symm)
  obtain ⟨d,τ,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  change ∀ z : ℍ, (P⁻¹*(d:SL(2,ℝ))*C) • z = τ +ᵥ z at hShift
  have hAll (e γ : Δ) : (inFrame P (γ:SL(2,ℝ)) • ((P⁻¹*(e:SL(2,ℝ))) • z)).im ≤ (S • z).im := by
    let b := (d⁻¹*(γ*e))⁻¹
    have hFr : inFrame P (γ:SL(2,ℝ))*(P⁻¹*(e:SL(2,ℝ))) =
        (P⁻¹*(d:SL(2,ℝ))*C)*M b := by
      simp only [inFrame,M,b,Subgroup.coe_mul,Subgroup.coe_inv]
      group
    rw [←mul_smul,hFr,mul_smul,hShift,UpperHalfPlane.vadd_im,hA']
    exact hMax b
  have hCellS : S • z ∈ originHeightCell Δ P := fun γ => hAll δ γ
  have hCellT : T • z ∈ originHeightCell Δ P :=
    fun γ => (hAll ε γ).trans_eq hHeight.symm
  have hF : S • z ∈ frontier (originHeightCell Δ P) :=
    (finiteOrigin_actual_red_frontier_iff_deck_tie t R (S • z)).mpr
      ⟨hCellS,σ,hN ▸ hLow,by rw [←hN,hA,hHeight]⟩
  have hInv : inFrame P ((σ⁻¹:Δ):SL(2,ℝ)) = N⁻¹ := by
    rw [hN]
    simp only [inFrame,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hN' : inFrame P ((σ⁻¹:Δ):SL(2,ℝ)) 1 0 ≠ 0 := by
    rw [hInv,Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hLow
  have hRev : (N⁻¹ • (T • z)).im = (T • z).im := by
    conv_lhs => rw [←hA z,inv_smul_smul]
    exact hHeight.symm
  have hF' : T • z ∈ frontier (originHeightCell Δ P) :=
    (finiteOrigin_actual_red_frontier_iff_deck_tie t R (T • z)).mpr
      ⟨hCellT,σ⁻¹,hN',by rwa [hInv]⟩
  exact ⟨hF,hF',by rw [hA,hHeight]⟩

/-- Any two actual root lifts marked by the two endpoints of one
ordinary seam are red along the entire same original dual edge.
Their relative frame gives the circle for that marked visit. -/
theorem actual_finite_ordinary_seam_marked_root_red_arc (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hAdj : AdjacentSides (.inl t.val) v j w k) (d δ ε : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let N := T*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    N 1 0 ≠ 0 ∧ ∀ z : ℍ,
      klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d)) (finiteOriginKleinDualCenter t R (w,d)) →
      S • z ∈ frontier (originHeightCell Δ P) ∧
        T • z ∈ frontier (originHeightCell Δ P) ∧
        (N • (S • z)).im = (S • z).im := by
  intro Δ P G S T N hS hT
  obtain ⟨a,b,ha,hb,hNe⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j k hAdj d
  obtain ⟨hLow,hArc⟩ := actual_finite_marked_root_pair_red_arc t R a b δ ε hNe
    (by rwa [ha]) (by rwa [hb])
  refine ⟨hLow,fun z hz => ?_⟩
  have h := (actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w j k hAdj d z a b ha hb).mp hz
  exact hArc z h.1 h.2

/-- Every root lift with the prescribed original corner has the same
strict incoming and outgoing sides at the original cubic center. -/
theorem actual_finite_marked_cubic_corner_strict_in_out (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab) (d δ : R.cusps.lift.group) (j : Fin 3)
    (y : ℍ) (hy : finiteOriginKleinDualCenter t R (v,d) = klein y) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    S • y ∈ frontier (originHeightCell Δ P) ∧
    ∀ (w : Vertex (.inl t.val)) (k : Fin 3) (z : ℍ), z ≠ y →
      klein z ∈ segment ℝ (klein y) (finiteOriginKleinDualCenter t R (w,d)) →
      ((AdjacentSides (.inl t.val) v j w k ∨ AdjacentSides (.inl t.val) w k v j) →
        S • z ∈ frontier (originHeightCell Δ P) ∧ (S • z).re < (S • y).re) ∧
      ((AdjacentSides (.inl t.val) v (j+2) w k ∨ AdjacentSides (.inl t.val) w k v (j+2)) →
        S • z ∈ frontier (originHeightCell Δ P) ∧ (S • y).re < (S • z).re) := by
  intro Δ P G S hInf
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨u,_,δ',hu,_,hInf',hRed,hSides⟩ :=
    actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hv d j
  have hU : u = y := klein_injective (hu.symm.trans hy)
  rw [hU] at hRed
  let T := P⁻¹*(δ':SL(2,ℝ))
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ δ'
    (G j) (finiteOriginKleinTileCorner_norm t R (v,d) j) hInf hInf'
  obtain ⟨a,ha,hP⟩ := finiteOriginUnitFrame_primitive t R
  rw [frontier_originHeightCell_eq_red_graph Δ P a ha hP] at hRed
  have hSameGraph (z : ℍ) : T • z ∈ frontier (originHeightCell Δ P) →
      S • z ∈ frontier (originHeightCell Δ P) := by
    intro hz
    rw [frontier_originHeightCell_eq_red_graph Δ P a ha hP] at hz ⊢
    change (S • z).im = originRedHeight Δ P (S • z).re
    rw [hn z,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,add_comm (n:ℝ),
      originRedHeight_int_periodic Δ P a ha hP]
    exact hz
  have hSRed : S • y ∈ frontier (originHeightCell Δ P) := by
    apply hSameGraph
    rw [frontier_originHeightCell_eq_red_graph Δ P a ha hP]
    exact hRed
  refine ⟨hSRed,fun w k z hzy hz => ?_⟩
  have hp := hSides w k z (by simpa only [hu,hU] using hz)
  have hStrict (hR : T • z ∈ frontier (originHeightCell Δ P)) : (T • z).re ≠ (T • y).re := by
    intro he
    rw [frontier_originHeightCell_eq_red_graph Δ P a ha hP] at hR
    have hEq : T • z = T • y :=
      UpperHalfPlane.ext (Complex.ext he (hR.trans ((congrArg (originRedHeight Δ P) he).trans hRed.symm)))
    apply hzy
    have h' := congrArg (fun x : ℍ => T⁻¹ • x) hEq
    simpa only [inv_smul_smul] using h'
  constructor
  · intro hAdj
    obtain ⟨hRedz,hRe⟩ := hp.1 hAdj
    rw [hU] at hRe
    have hLt : (T • z).re < (T • y).re := lt_of_le_of_ne hRe (hStrict hRedz)
    refine ⟨hSameGraph z hRedz,?_⟩
    rw [hn z,hn y,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_re,add_lt_add_iff_left]
    exact hLt
  · intro hAdj
    obtain ⟨hRedz,hRe⟩ := hp.2 hAdj
    rw [hU] at hRe
    have hLt : (T • y).re < (T • z).re := lt_of_le_of_ne hRe (hStrict hRedz).symm
    refine ⟨hSameGraph z hRedz,?_⟩
    rw [hn z,hn y,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_re,add_lt_add_iff_left]
    exact hLt

end WP.V5.Brownian.BC
