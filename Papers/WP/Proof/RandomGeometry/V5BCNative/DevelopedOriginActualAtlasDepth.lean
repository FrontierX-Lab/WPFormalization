import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

/-! Compact sets in the actual cover see uniformly bounded cusp-frame
depth in each original developed ideal triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Metric
open scoped MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving.Joint

private theorem actual_atlas_labelled_cusp_height_on_compact
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (i : Fin (t.val.1.numLeaves+2)) (K : Set ℍ) (hK : IsCompact K) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let A : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, ∀ d : Deck Γ, ((A⁻¹*(d:PSL2)) • z).im ≤ M := by
  intro Γ A
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let P := R.cusps.atlas.scaling (R.cusps.labels i)
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hP := atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i)
  have hForm := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  let v (z : ℍ) := (P⁻¹ • z).im
  have hcont : Continuous v := UpperHalfPlane.continuous_im.comp (isometry_smul ℍ P⁻¹).continuous
  have hMax : Continuous (fun z => max (v z) (v z)⁻¹) :=
    hcont.max (hcont.inv₀ fun z => (P⁻¹ • z).im_pos.ne')
  obtain ⟨M,hM⟩ := (hK.image hMax).bddAbove
  refine ⟨max 1 M,one_pos.trans_le (le_max_left _ _),fun z hz d => ?_⟩
  let a := R.cusps.lift.equivalence.symm d
  let w := P⁻¹ • z
  have hAction : (A⁻¹*(d:PSL2)) • z = inFrame P (a:SL(2,ℝ)) • w := by
    have he : R.cusps.lift.equivalence a = d := R.cusps.lift.equivalence.apply_symm_apply d
    rw [mul_smul,←he,lift_action Γ R.cusps.lift a z]
    change (QuotientGroup.mk P:PSL2)⁻¹ • ((a:SL(2,ℝ)) • z) = _
    rw [←QuotientGroup.mk_inv,mk_smul]
    change P⁻¹ • ((a:SL(2,ℝ)) • z) = (P⁻¹*(a:SL(2,ℝ))*P) • (P⁻¹ • z)
    rw [mul_smul,mul_smul,smul_inv_smul]
  rw [hAction]
  apply le_trans _ ((hM (mem_image_of_mem _ hz)).trans (le_max_right _ _))
  change (inFrame P (a:SL(2,ℝ)) • w).im ≤ max w.im w.im⁻¹
  by_cases ha : a ∈ Subgroup.zpowers p
  · obtain ⟨n,hn⟩ := ha
    change p^n = a at hn
    rw [←hn]
    have hh := framed_parabolic_zpow P p 1 hForm n w
    rw [mul_one] at hh
    change ((P⁻¹ * (((p^n:Δ):SL(2,ℝ))) * P) • w).im ≤ _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,hh,inv_smul_smul,UpperHalfPlane.vadd_im]
    exact le_max_left _ _
  · exact (actual_unit_cusp_other_translate_height Δ P p a hP hForm ha w).trans
      (le_max_right _ _)

/-- A compact set in the true development bounds all three ideal-corner
heights of every meeting translate of each actual tile. The ideal
vertices at infinity in the folded leaf charts use their own labels. -/
theorem actual_finite_tile_depth_bounded_on_compact
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v : Vertex (.inl t.val))
    (K : Set ℍ) (hK : IsCompact K) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    ∃ M : ℝ, 0 < M ∧ ∀ (d : Deck Γ) (u : ℍ),
      (d:PSL2) • (R.geometry.atlas.chart v • u) ∈ K →
        ∀ j : Fin 3, ((cubicOriginFrame j)⁻¹ • u).im ≤ M := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ
  let B := R.geometry.atlas.chart v
  let L : LambdaTriple := fun j => finiteOriginScale t.val * vertexLambdas (.inl t.val) v j
  let i₀ : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  have hL (j : Fin 3) : 0 < L j :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v j)
  have hH (j : Fin 3) : 0 < cubicOriginHeight L j := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hBound (j : Fin 3) : ∃ M : ℝ, 0 < M ∧ ∀ (d : Deck Γ) (u : ℍ),
      (d:PSL2) • (B • u) ∈ K → ((cubicOriginFrame j)⁻¹ • u).im ≤ M := by
    by_cases hSite : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome
    · let A : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i₀))
      obtain ⟨γ,hRatio⟩ := actual_finite_origin_site_in_deck_orbit t R v j hSite
      obtain ⟨M,hM,hBound⟩ := actual_atlas_labelled_cusp_height_on_compact t R i₀ K hK
      refine ⟨cubicOriginHeight L j*M,mul_pos (hH j) hM,fun d u hu => ?_⟩
      let z := (d:PSL2) • (B • u)
      have hP : B • u = (d:PSL2)⁻¹ • z := (inv_smul_smul _ _).symm
      have hTop := hRatio (B • u)
      change cubicOriginHeight L j / ((B*cubicOriginFrame j)⁻¹ • (B • u)).im =
        1/((A⁻¹*(γ:PSL2)⁻¹) • (B • u)).im at hTop
      have hEq : (A⁻¹*(γ:PSL2)⁻¹) • (B • u) = (A⁻¹*((γ⁻¹*d⁻¹:Deck Γ):PSL2)) • z := by
        rw [hP,←mul_smul]
        simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
      rw [mul_inv_rev,mul_smul,inv_smul_smul,hEq] at hTop
      have hU := (div_eq_div_iff ((cubicOriginFrame j)⁻¹ • u).im_pos.ne'
        ((A⁻¹*((γ⁻¹*d⁻¹:Deck Γ):PSL2)) • z).im_pos.ne').mp hTop
      rw [one_mul] at hU
      rw [←hU]
      exact mul_le_mul_of_nonneg_left (hBound z hu _) (hH j).le
    · have hj : j = 2 := by tauto
      have hLeaf : IsLeaf (.inl t.val) v := by
        change vertexAngles (.inl t.val) v = none
        cases h : vertexAngles (.inl t.val) v with
        | none => rfl
        | some ab => exact False.elim (hSite (Or.inr (by simp [h])))
      let i := R.leafLabels.symm ⟨v,hLeaf⟩
      let l : Fin (t.val.1.numLeaves+2) := ⟨i.val,by omega⟩
      let P := R.cusps.atlas.scaling (R.cusps.labels l)
      let A : PSL2 := QuotientGroup.mk P
      have hI : (R.leafLabels i).val = v := congrArg Subtype.val
        (R.leafLabels.apply_symm_apply ⟨v,hLeaf⟩)
      obtain ⟨M,hM,hBound⟩ := actual_atlas_labelled_cusp_height_on_compact t R l K hK
      refine ⟨M,hM,fun d u hu => ?_⟩
      let z := (d:PSL2) • (B • u)
      have hE := actual_finite_leaf_cusp_frame_height_eq t R i (B • u)
      change (P⁻¹ • (B • u)).im = ((R.geometry.atlas.chart (R.leafLabels i).val)⁻¹ • (B • u)).im at hE
      rw [hI,show R.geometry.atlas.chart v = B from rfl,inv_smul_smul] at hE
      have hA : (A⁻¹ * ((d⁻¹:Deck Γ):PSL2)) • z = P⁻¹ • (B • u) := by
        rw [Subgroup.coe_inv,mul_smul,show z = (d:PSL2) • (B • u) from rfl,inv_smul_smul]
        change (QuotientGroup.mk P:PSL2)⁻¹ • _ = _
        rw [←QuotientGroup.mk_inv,mk_smul]
      have hZ := hBound z hu d⁻¹
      change ((A⁻¹ * ((d⁻¹:Deck Γ):PSL2)) • z).im ≤ _ at hZ
      rw [hA,hE] at hZ
      rw [hj,show cubicOriginFrame 2 = (1:PSL2) by simp [cubicOriginFrame],inv_one,one_smul]
      exact hZ
  choose M hM hB using hBound
  let C := M 0 + M 1 + M 2
  refine ⟨C,add_pos (add_pos (hM 0) (hM 1)) (hM 2),fun d u hu j => (hB j d u hu).trans ?_⟩
  have h0 := hM 0
  have h1 := hM 1
  have h2 := hM 2
  fin_cases j
  · change M 0 ≤ M 0+M 1+M 2
    linarith only [h1,h2]
  · change M 1 ≤ M 0+M 1+M 2
    linarith only [h0,h2]
  · change M 2 ≤ M 0+M 1+M 2
    linarith only [h0,h1]

private theorem bounded_tile_corner_heights_compact (M : ℝ) (hM : 0 < M) :
    IsCompact {z : ℍ | z ∈ triangleRegion ∧ ∀ j : Fin 3, ((cubicOriginFrame j)⁻¹ • z).im ≤ M} := by
  let S := {z : ℍ | z ∈ triangleRegion ∧ ∀ j : Fin 3, ((cubicOriginFrame j)⁻¹ • z).im ≤ M}
  have hClosed : IsClosed S := by
    have he : S = triangleRegion ∩ ⋂ j : Fin 3, {z | ((cubicOriginFrame j)⁻¹ • z).im ≤ M} := by
      ext z
      simp [S]
    rw [he]
    exact (isClosed_closedSemiIdealTriangle _ _ _ _).inter (isClosed_iInter fun j =>
      isClosed_le (UpperHalfPlane.continuous_im.comp (isometry_smul ℍ (cubicOriginFrame j)⁻¹).continuous)
        continuous_const)
  let e := 1/(3*M)
  have he : 0 < e := by dsimp only [e]; positivity
  let A := max 1 ((2+M^2)/(2*e))
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let R := Real.log (2*A)
  have hR : 0 ≤ R := Real.log_nonneg (by linarith only [hA])
  have hBound : S ⊆ closedBall UpperHalfPlane.I R := by
    intro z hz
    rcases hz with ⟨hz,hzM⟩
    have hTri := (triangleRegion_iff z).mp hz
    have hRe : 0 ≤ z.re ∧ z.re ≤ 1 := ⟨hTri.1,hTri.2.1⟩
    have hTriR : z.re ≤ z.re^2+z.im^2 := by
      have h := hTri.2.2
      rw [Complex.normSq_apply] at h
      change z.re ≤ z.re*z.re+z.im*z.im at h
      nlinarith only [h]
    have hUp := hzM 2
    rw [show cubicOriginFrame 2 = (1:PSL2) by simp [cubicOriginFrame],inv_one,one_smul] at hUp
    let L : LambdaTriple := fun _ => Real.sqrt 2
    have hData : horocycleData L = (1,1,1) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 ≠ 0 := mul_ne_zero
        (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [horocycleData,L,div_self hs]
    have hLevels := cubicOriginHeight_model_ratios L (fun _ => Real.sqrt_pos.mpr (by norm_num)) z
    have hA0 : 1/M ≤ (z.re^2+z.im^2)/z.im := by
      have h := hLevels.1
      change (horocycleData L).1⁻¹ / ((cubicOriginFrame 0)⁻¹ • z).im =
        (z.re^2+z.im^2)/((horocycleData L).1*z.im) at h
      rw [hData] at h
      simp only [inv_one,one_mul] at h
      rw [←h]
      exact one_div_le_one_div_of_le ((cubicOriginFrame 0)⁻¹ • z).im_pos (hzM 0)
    have hA1 : 1/M ≤ ((z.re-1)^2+z.im^2)/z.im := by
      have h := hLevels.2.1
      change (horocycleData L).2.1⁻¹ / ((cubicOriginFrame 1)⁻¹ • z).im =
        ((z.re-1)^2+z.im^2)/((horocycleData L).2.1*z.im) at h
      rw [hData] at h
      simp only [inv_one,one_mul] at h
      rw [←h]
      exact one_div_le_one_div_of_le ((cubicOriginFrame 1)⁻¹ • z).im_pos (hzM 1)
    have hDown : e ≤ z.im := by
      have hEasy (x : ℝ) (h₁ : 0 ≤ x) (h₂ : x ≤ 1/2)
          (hTri : x ≤ x^2+z.im^2)
          (hClose : 1/M ≤ (x^2+z.im^2)/z.im) : e ≤ z.im := by
        have hSmall : x^2 ≤ x/2 := by
          nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
        have hNum : x^2+z.im^2 ≤ 3*z.im^2 := by
          nlinarith only [hTri,hSmall]
        have hY : 1/M ≤ 3*z.im := hClose.trans ((div_le_iff₀ z.im_pos).mpr (by
          simpa only [mul_assoc,pow_two] using hNum))
        have hY' := (div_le_iff₀ hM).mp hY
        exact (div_le_iff₀ (mul_pos (by norm_num) hM)).mpr (by
          nlinarith only [hY'])
      by_cases h : z.re ≤ 1/2
      · exact hEasy z.re hRe.1 h hTriR hA0
      · apply hEasy (1-z.re) (by linarith only [hRe.2])
          (by linarith only [le_of_not_ge h]) (by nlinarith only [hTriR])
        simpa only [show (1-z.re)^2 = (z.re-1)^2 by ring] using hA1
    have hCosh : Real.cosh (dist z UpperHalfPlane.I) ≤ A := by
      rw [UpperHalfPlane.cosh_dist',UpperHalfPlane.I_re,UpperHalfPlane.I_im,
        sub_zero,one_pow,mul_one]
      have hUpper : z.re^2 ≤ 1^2 := (sq_le_sq₀ hRe.1 zero_le_one).mpr hRe.2
      have hY := (sq_le_sq₀ z.im_pos.le hM.le).mpr hUp
      calc
        _ ≤ (2+M^2)/(2*z.im) :=
          div_le_div_of_nonneg_right (by nlinarith only [hUpper,hY]) (by positivity)
        _ ≤ (2+M^2)/(2*e) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hDown (by norm_num))
        _ ≤ A := le_max_right _ _
    have hCosR : A < Real.cosh R := by
      dsimp only [R]
      rw [Real.cosh_eq,Real.exp_neg,Real.exp_log (mul_pos (by norm_num) hApos)]
      linarith only [inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) hApos)]
    exact mem_closedBall.mpr ((Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg hR).mp
      (hCosh.trans_lt hCosR)).le
  exact (isCompact_closedBall _ _).of_isClosed_subset hClosed hBound

/-- The actual developed finite atlas is locally finite, including the
folded-leaf triangles and all their original deck translates. -/
theorem actual_finite_atlas_locallyFinite (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    LocallyFinite fun a : Vertex (.inl t.val) × Deck Γ =>
      (fun z : ℍ => (a.2:PSL2) • (R.geometry.atlas.chart a.1 • z)) '' triangleRegion := by
  intro Γ
  let := R.verticesFinite
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  intro z
  let K := closedBall z 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let A (v : Vertex (.inl t.val)) : Set (Deck Γ) :=
    {a | (((fun u : ℍ => (a:PSL2) • (R.geometry.atlas.chart v • u)) '' triangleRegion) ∩ K).Nonempty}
  have hA (v : Vertex (.inl t.val)) : (A v).Finite := by
    obtain ⟨M,hM,hAll⟩ := actual_finite_tile_depth_bounded_on_compact t R v K hK
    let T := {u : ℍ | u ∈ triangleRegion ∧ ∀ j : Fin 3, ((cubicOriginFrame j)⁻¹ • u).im ≤ M}
    let U := (fun u : ℍ => R.geometry.atlas.chart v • u) '' T
    have hU : IsCompact U := (bounded_tile_corner_heights_compact M hM).image
      (continuous_const_smul _)
    let F : Set Δ := {g | (((fun u : ℍ => g • u) '' U) ∩ K).Nonempty}
    have hF : F.Finite := finite_disjoint_inter_image (Γ := Δ) hU hK
    apply (hF.image R.cusps.lift.equivalence).subset
    intro a ha
    obtain ⟨u,⟨v₀,hv₀,rfl⟩,hu⟩ := ha
    let g := R.cusps.lift.equivalence.symm a
    have hg : R.cusps.lift.equivalence g = a := R.cusps.lift.equivalence.apply_symm_apply _
    have hG : (a:PSL2) • (R.geometry.atlas.chart v • v₀) =
        g • (R.geometry.atlas.chart v • v₀) := by
      rw [←hg]
      exact lift_action Γ R.cusps.lift g _
    refine ⟨g,?_,hg⟩
    have hMem : R.geometry.atlas.chart v • v₀ ∈ U :=
      ⟨v₀,⟨hv₀,hAll a v₀ hu⟩,rfl⟩
    exact ⟨_,⟨_,hMem,hG.symm⟩,hu⟩
  let F := ⋃ v, (fun a => (v,a)) '' A v
  have hF : F.Finite := Set.finite_iUnion fun v => (hA v).image fun a => (v,a)
  refine ⟨ball z 1,isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),hF.subset ?_⟩
  rintro ⟨v,a⟩ h
  refine mem_iUnion.mpr ⟨v,a,?_,rfl⟩
  obtain ⟨u,h₁,h₂⟩ := h
  exact ⟨u,h₁,ball_subset_closedBall h₂⟩

end WP.V5.Brownian.BC
