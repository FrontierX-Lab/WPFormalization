import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedCubicEdge

/-! Both physical views of an ordinary folded leaf meet at its single
original ideal cusp and enter it on opposite sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem between_mem_finite_ray_abscissas {x a r : ℝ}
    (hX : min a r < x) (hY : x < max a r) :
    ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*a+θ*r := by
  have hA : a ≠ r := by
    intro he
    rw [he,min_self] at hX
    rw [he,max_self] at hY
    exact hX.not_ge hY.le
  let θ := (x-a)/(r-a)
  have hθ : θ ∈ Ico (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne hA with ha | hr
    · rw [min_eq_left ha.le] at hX
      rw [max_eq_right ha.le] at hY
      exact ⟨div_nonneg (sub_nonneg.mpr hX.le) (sub_nonneg.mpr ha.le),
        (div_lt_one (sub_pos.mpr ha)).mpr (sub_lt_sub_right hY _)⟩
    · rw [min_eq_right hr.le] at hX
      rw [max_eq_left hr.le] at hY
      have hNon : 0 ≤ θ := by
        dsimp only [θ]
        rw [show x-a = -(a-x) by ring,show r-a = -(a-r) by ring,neg_div_neg_eq]
        exact div_nonneg (sub_nonneg.mpr hY.le) (sub_nonneg.mpr hr.le)
      refine ⟨hNon,?_⟩
      rw [div_lt_iff_of_neg (sub_neg.mpr hr),one_mul]
      exact sub_lt_sub_right hX _
  refine ⟨θ,hθ,?_⟩
  dsimp only [θ]
  field_simp [(sub_ne_zero.mpr hA.symm)]
  ring

/-- The deck generator of a true folded leaf carries its first decorated
origin pole to the second and fixes the original folded ideal point. -/
theorem actual_finite_folded_leaf_cyclic_corner_transfer (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (i : Fin (t.val.1.numLeaves+1)) (d : R.cusps.lift.group) :
    let v := (R.leafLabels i).val
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∃ g : R.cusps.lift.group,
      let B := Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))
      kleinAction B (G 0) = G 1 ∧ kleinAction B (G 2) = G 2 := by
  intro v G
  let S := finiteOriginKleinChart t R v
  let B := (d:SL(2,ℝ))*S
  let L := leafTranslationSL
  have hS := finiteOriginKleinChart_mk t R v
  obtain ⟨e,he,_⟩ := actual_finite_folded_partner_coplanar t R i S hS d 1
  let g := e*d⁻¹
  have hB : (g:SL(2,ℝ))*B = (e:SL(2,ℝ))*S := by
    simp only [g,B,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hMk : (QuotientGroup.mk ((g:SL(2,ℝ))*B):PSL2) = QuotientGroup.mk (B*L) := by
    rw [hB]
    simpa only [zpow_one] using he
  have hCorners (j : Fin 3) : triangleKleinCorner j ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
  have hAct (j : Fin 3) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))) (G j) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
          (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ L) (triangleKleinCorner j)) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)) = _
    rw [←slKleinAction_mul_closed _ _ (hCorners j),
      slKleinAction_eq_of_mk_eq_closed _ _ hMk (hCorners j),slKleinAction_mul_closed _ _ (hCorners j)]
  refine ⟨g,?_,?_⟩
  · rw [hAct,show kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ L) (triangleKleinCorner 0) =
      triangleKleinCorner 1 from actual_fold_translation_klein_corner_images.1]
    rfl
  · rw [hAct,show kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ L) (triangleKleinCorner 2) =
      triangleKleinCorner 2 from actual_fold_translation_klein_corner_images.2]
    rfl

/-- At a true folded leaf, the two original red ray copies meet at one
finite ideal abscissa in compatible root lifts. Their other endpoints
lie on opposite sides of this abscissa. -/
theorem actual_finite_folded_leaf_red_rays_meet_at_ideal_corner_with_frames (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let p := finiteOriginKleinTileCorner t R (v,d) 2
    ∃ (w : Vertex (.inl t.val)) (k : Fin 3) (y : ℍ) (δ σ : Δ),
      (AdjacentSides (.inl t.val) v 0 w k ∨ AdjacentSides (.inl t.val) w k v 0) ∧
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let N := inFrame P (σ:SL(2,ℝ))
      let T := N*S
      let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
      let r := q.re/(1-q.im)
      let E := klein ⁻¹' segment ℝ (klein y) p
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p = q ∧ q ≠ Complex.I ∧
      (∀ A ∈ ({S,T}:Set SL(2,ℝ)), (fun z : ℍ => (A • z).re) '' E =
        {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*(A • y).re+θ*r}) ∧
      (((S • y).re < r ∧ r < (T • y).re) ∨ ((T • y).re < r ∧ r < (S • y).re)) ∧
      N 1 0 ≠ 0 ∧ ∀ z ∈ E, (T • z).im = (S • z).im := by
  intro Δ P v p
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let n : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels n)
  let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
  let G := finiteOriginKleinTileCorner t R (v,d)
  have hv : IsLeaf (.inl t.val) v := (R.leafLabels i).property
  have hv' : vertexAngles (.inl t.val) v = none := hv
  obtain ⟨g,hg₀,hg₂⟩ := actual_finite_folded_leaf_cyclic_corner_transfer t R i d
  let J := Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))
  change kleinAction J (G 0) = G 1 at hg₀
  change kleinAction J p = p at hg₂
  obtain ⟨a,ha⟩ := actual_finite_klein_decorated_corner_has_site t R v d 0 (Or.inl (by decide))
  let b := g*a
  have ha' : originKleinPole (M a) = G 0 := ha
  have hb' : originKleinPole (M b) = G 1 := by
    have h : M b = M a*(g:SL(2,ℝ))⁻¹ := by
      simp only [M,b,Subgroup.coe_inv,Subgroup.coe_mul,mul_inv_rev,mul_assoc]
    rw [h,originKleinPole_precompose,ha']
    exact hg₀
  have hNe : originKleinPole (M a) ≠ originKleinPole (M b) := by
    rw [ha',hb']
    intro he
    have h := finiteOriginKleinTileCorner_orient_pos t R (v,d) 0
    change 0 < orient (G 0) (G 1) (G 2) at h
    rw [he,orient] at h
    simp [cross] at h
  obtain ⟨w,k,hAdj⟩ : ∃ w k, AdjacentSides (.inl t.val) v 0 w k ∨ AdjacentSides (.inl t.val) w k v 0 := by
    rcases actual_finiteAtlas_side_incidence t.val v 0 with ⟨w,k,h⟩ | ⟨w,k,h⟩ | ⟨_,h⟩
    · exact ⟨w,k,.inl h⟩
    · exact ⟨w,k,.inr h⟩
    · exact (h rfl).elim
  have hw : (vertexAngles (.inl t.val) w).isSome := by
    rcases hAdj with h | h
    · simpa [hv'] using actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w 0 k h
    · simpa [hv'] using actual_finiteAtlas_ordinary_side_has_cubic t.val hN w v k 0 h
  obtain ⟨ab,hw'⟩ := Option.isSome_iff_exists.mp hw
  have hPv := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
  simp only [hv'] at hPv
  have hPw := (actual_finite_atlas_plane_eq_dual_support t R (w,d)).2.2
  simp only [hw'] at hPw
  obtain ⟨z,_,_,hz⟩ := hPw
  let y := ((d:SL(2,ℝ))*finiteOriginKleinChart t R w) • z
  have hy : finiteOriginKleinDualCenter t R (w,d) = klein y := hz
  have hp' : finiteOriginKleinDualCenter t R (v,d) = p := hPv
  let E := klein ⁻¹' segment ℝ (klein y) p
  have hSv (z : ℍ) (hz : z ∈ E) :
      (M a • z).im = (M b • z).im ∧ ∀ e : Δ, (M e • z).im ≤ (M a • z).im := by
    rcases hAdj with h | h
    · apply (actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w 0 k h d z a b ha' hb').mp
      rwa [hp',hy,segment_symm]
    · let H := finiteOriginKleinTileCorner t R (w,d)
      have hS := actual_finite_klein_seam_corners R.geometry.atlas w v k 0 h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      have ha'' : originKleinPole (M a) = H (k+1) := ha'.trans hS.2.1.symm
      have hb'' : originKleinPole (M b) = H k := hb'.trans hS.1.symm
      have hz' : klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (w,d))
          (finiteOriginKleinDualCenter t R (v,d)) := by rwa [hp',hy]
      have hc := (actual_finite_ordinary_seam_dual_eq_voronoi t R hN w v k 0 h d z b a hb'' ha'').mp hz'
      exact ⟨hc.1.symm,fun e => (hc.2 e).trans_eq hc.1⟩
  obtain ⟨η,hPhase⟩ := actual_origin_nearest_pair_root_frontier_with_phase t R
  let δ := η*a⁻¹
  let σ := (η*b⁻¹)*δ⁻¹
  let S := P⁻¹*(δ:SL(2,ℝ))
  let N := inFrame P (σ:SL(2,ℝ))
  let T := N*S
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
  let r := q.re/(1-q.im)
  obtain ⟨hLow,hRay⟩ := hPhase a b hNe
  have hRed (z : ℍ) (hz : z ∈ E) :
      S • z ∈ frontier (originHeightCell Δ P) ∧ T • z ∈ frontier (originHeightCell Δ P) ∧
        (T • z).re ≠ (S • z).re := by
    obtain ⟨e₀,e₁⟩ := hSv z hz
    have h := hRay z e₀ e₁
    have he : T • z = N • (S • z) := mul_smul N S z
    rw [he]
    exact ⟨h.1,h.2.2.1,by simpa only [Int.cast_zero,add_zero] using h.2.2.2.2 0⟩
  have hT : T = S*(g:SL(2,ℝ))⁻¹ := by
    simp only [T,N,inFrame,S,σ,δ,b,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hQ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p = q := by
    have hpC : p ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (finiteOriginKleinTileCorner_norm t R (v,d) 2).le
    rw [hT,slKleinAction_mul_closed _ _ hpC]
    have he := kleinAction_inv_closedDisk J hpC
    rw [hg₂] at he
    exact congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S)) (by
      simpa only [map_inv] using he)
  have hpNorm : ‖p‖ = 1 := finiteOriginKleinTileCorner_norm t R (v,d) 2
  have hSWin := finiteOrigin_root_red_ray_abscissas_under_frame t R y p hpNorm S
    (fun z hz => (hRed z hz).1)
  have hTWin := finiteOrigin_root_red_ray_abscissas_under_frame t R y p hpNorm T
    (fun z hz => (hRed z hz).2.1)
  simp only [hQ] at hTWin
  let hProj := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  have hInj : Set.InjOn hProj {z : ℍ | z ∈ E ∧ klein z ≠ klein y ∧ klein z ≠ p} := by
    rcases hAdj with h | h
    · have he := actual_finite_open_ordinary_dual_edge_projection_injective t R hN v w 0 k h d
      simp only [hy,hp',segment_symm ℝ p (klein y),and_comm (a := _ ≠ p)] at he
      exact he
    · have he := actual_finite_open_ordinary_dual_edge_projection_injective t R hN w v k 0 h d
      simpa only [E,hProj,Δ,hy,hp',mem_preimage] using he
  refine ⟨w,k,y,δ,σ,hAdj,hy,hQ,hSWin.1,?_,?_,?_⟩
  · intro A hA
    rcases hA with h | h
    · have ha : A = S := h
      rw [ha]
      exact hSWin.2.2
    · have ha : A = T := h
      rw [ha]
      exact hTWin.2.2
  · let s := (S • y).re
    let u := (T • y).re
    have hSameSide (x : ℝ) (hs₀ : min s r < x) (hs₁ : x < max s r)
        (ht₀ : min u r < x) (ht₁ : x < max u r) : False := by
      have hx₀ : x ∈ (fun z : ℍ => (S • z).re) '' E := by
        rw [hSWin.2.2]
        exact between_mem_finite_ray_abscissas hs₀ hs₁
      have hx₁ : x ∈ (fun z : ℍ => (T • z).re) '' E := by
        rw [hTWin.2.2]
        exact between_mem_finite_ray_abscissas ht₀ ht₁
      obtain ⟨z₀,hz₀,hx₀⟩ := hx₀
      obtain ⟨z₁,hz₁,hx₁⟩ := hx₁
      have hFin (x a : ℝ) (h₀ : min a r < x) (h₁ : x < max a r) : x ≠ a := by
        intro he
        rw [he] at h₀ h₁
        rcases le_total a r with ha | ha
        · exact (lt_irrefl _) (by rwa [min_eq_left ha] at h₀)
        · exact (lt_irrefl _) (by rwa [max_eq_left ha] at h₁)
      have hZ₀ : klein z₀ ≠ klein y := by
        intro he
        have he' := klein_injective he
        exact hFin x s hs₀ hs₁ (hx₀.symm.trans (congrArg (fun z : ℍ => (S • z).re) he'))
      have hZ₁ : klein z₁ ≠ klein y := by
        intro he
        have he' := klein_injective he
        exact hFin x u ht₀ ht₁ (hx₁.symm.trans (congrArg (fun z : ℍ => (T • z).re) he'))
      have hIdeal (z : ℍ) : klein z ≠ p := fun he => (klein_norm_lt_one z).ne (he ▸ hpNorm)
      have hRe : (S • z₀).re = (T • z₁).re := hx₀.trans hx₁.symm
      obtain ⟨a,ha,hForm⟩ := finiteOriginUnitFrame_primitive t R
      have h₀ := (hRed z₀ hz₀).1
      have h₁ := (hRed z₁ hz₁).2.1
      rw [frontier_originHeightCell_eq_red_graph Δ P a ha hForm] at h₀ h₁
      have hEq : S • z₀ = T • z₁ :=
        UpperHalfPlane.ext (Complex.ext hRe (h₀.trans ((congrArg (originRedHeight Δ P) hRe).trans h₁.symm)))
      have hPS : P • (S • z₀) = δ • z₀ := by
        change P • ((P⁻¹*(δ:SL(2,ℝ))) • z₀) = (δ:SL(2,ℝ)) • z₀
        rw [mul_smul,smul_inv_smul]
      have hPT : P • (T • z₁) = σ • (δ • z₁) := by
        change P • ((inFrame P (σ:SL(2,ℝ))*(P⁻¹*(δ:SL(2,ℝ)))) • z₁) =
          (σ:SL(2,ℝ)) • ((δ:SL(2,ℝ)) • z₁)
        simp only [inFrame,mul_smul,smul_inv_smul]
      have hE := congrArg (fun z : ℍ => hProj (P • z)) hEq
      simp only [hProj,hPS,hPT,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul] at hE
      have hId := hInj ⟨hz₀,hZ₀,hIdeal _⟩ ⟨hz₁,hZ₁,hIdeal _⟩ hE
      exact (hRed z₀ hz₀).2.2 (by simpa only [←hId] using hRe.symm)
    rcases lt_or_gt_of_ne hSWin.2.1 with hs | hs <;> rcases lt_or_gt_of_ne hTWin.2.1 with ht | ht
    · let x := (max s u+r)/2
      have hmax : max s u < r := max_lt hs ht
      have hx₀ : max s u < x := by dsimp only [x]; linarith only [hmax]
      have hx₁ : x < r := by dsimp only [x]; linarith only [hmax]
      exact (hSameSide x (by rw [min_eq_left hs.le]; exact (le_max_left _ _).trans_lt hx₀)
        (by rwa [max_eq_right hs.le]) (by rw [min_eq_left ht.le]; exact (le_max_right _ _).trans_lt hx₀)
        (by rwa [max_eq_right ht.le])).elim
    · exact .inl ⟨hs,ht⟩
    · exact .inr ⟨ht,hs⟩
    · let x := (r+min s u)/2
      have hmin : r < min s u := lt_min hs ht
      have hx₀ : r < x := by dsimp only [x]; linarith only [hmin]
      have hx₁ : x < min s u := by dsimp only [x]; linarith only [hmin]
      exact (hSameSide x (by rwa [min_eq_right hs.le])
        (by rw [max_eq_left hs.le]; exact hx₁.trans_le (min_le_left _ _))
        (by rwa [min_eq_right ht.le])
        (by rw [max_eq_left ht.le]; exact hx₁.trans_le (min_le_right _ _))).elim
  · refine ⟨hLow,fun z hz => ?_⟩
    have h := hSv z hz
    change (T • z).im = (S • z).im
    rw [show T • z = N • (S • z) from mul_smul N S z]
    exact (hRay z h.1 h.2).2.2.2.1

/-- At a true folded leaf, the two original red ray copies meet at one
finite ideal abscissa in compatible root lifts. Their other endpoints
lie on opposite sides of this abscissa. -/
theorem actual_finite_folded_leaf_red_rays_meet_at_ideal_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let p := finiteOriginKleinTileCorner t R (v,d) 2
    ∃ (w : Vertex (.inl t.val)) (k : Fin 3) (y : ℍ) (δ σ : Δ),
      (AdjacentSides (.inl t.val) v 0 w k ∨ AdjacentSides (.inl t.val) w k v 0) ∧
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let T := inFrame P (σ:SL(2,ℝ))*S
      let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
      let r := q.re/(1-q.im)
      let E := klein ⁻¹' segment ℝ (klein y) p
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p = q ∧ q ≠ Complex.I ∧
      (∀ A ∈ ({S,T}:Set SL(2,ℝ)), (fun z : ℍ => (A • z).re) '' E =
        {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*(A • y).re+θ*r}) ∧
      (((S • y).re < r ∧ r < (T • y).re) ∨ ((T • y).re < r ∧ r < (S • y).re)) := by
  intro Δ P v p
  obtain ⟨w,k,y,δ,σ,hAdj,hy,hQ,hI,hWin,hOrd,_⟩ :=
    actual_finite_folded_leaf_red_rays_meet_at_ideal_corner_with_frames t R hN i d
  exact ⟨w,k,y,δ,σ,hAdj,hy,hQ,hI,hWin,hOrd⟩

end WP.V5.Brownian.BC
