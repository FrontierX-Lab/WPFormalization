import Papers.WP.Proof.Geometry.ActualUniformCusps.Generators
import Papers.WP.Proof.Geometry.CuspOpeningOldCuspStrip
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningLeafDevelopedHorocycles

/-! Identify the local developed horocycles with actual deck translates of
the original origin cusp horocycle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Function
open scoped UpperHalfPlane ENNReal MatrixGroups

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry Common
open WP.Geometry.HyperbolicGaussBonnet

private def horizontalAt (H : ℝ) (hH : 0 < H) (x : ℝ) : ℍ := ⟨⟨x,H⟩,hH⟩

private theorem sl_horizontal_height (A : SL(2,ℝ)) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2) := by
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (M • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom M z) = _
  rw [A.property,abs_one,one_mul]
  congr 1
  change Complex.normSq (((A 1 0:ℝ):ℂ)*(z:ℂ)+((A 1 1:ℝ):ℂ)) = _
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.add_im,Complex.mul_im,add_zero,UpperHalfPlane.re,UpperHalfPlane.im]
  ring

private theorem horocycle_intersection_countable_or_height_rescaled (g : PSL2) (H : ℝ)
    (hH : 0 < H) :
    {x : ℝ | (g • horizontalAt H hH x).im = 1}.Countable ∨ ∀ z : ℍ, (g • z).im = z.im/H := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  let c := A 1 0
  let d := A 1 1
  have hForm (x : ℝ) (hx : ((QuotientGroup.mk A : PSL2) • horizontalAt H hH x).im = 1) :
      (c*x+d)^2+(c*H)^2 = H := by
    change (A • horizontalAt H hH x).im = 1 at hx
    rw [sl_horizontal_height] at hx
    change H / ((c*x+d)^2+(c*H)^2) = 1 at hx
    have hDen : (c*x+d)^2+(c*H)^2 ≠ 0 := by
      intro he
      simp [he] at hx
    have he : H = (c*x+d)^2+(c*H)^2 := by simpa only [one_mul] using (div_eq_iff hDen).mp hx
    exact he.symm
  by_cases hc : c = 0
  · by_cases hd : d^2 = H
    · right
      intro z
      change (A • z).im = _
      rw [sl_horizontal_height]
      change z.im / ((c*z.re+d)^2+(c*z.im)^2) = z.im/H
      simp [hc,hd]
    · left
      have hempty : {x : ℝ | ((QuotientGroup.mk A : PSL2) • horizontalAt H hH x).im = 1} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have he := hForm x hx
        exact hd (by simpa [hc] using he)
      rw [hempty]
      exact Set.countable_empty
  · left
    let Δ := H - (c*H)^2
    have hInj : Injective (fun x : ℝ => c*x+d) := by
      intro x y he
      exact mul_left_cancel₀ hc (add_right_cancel he)
    apply Set.Countable.mono (s₂ := (fun x : ℝ => c*x+d) ⁻¹' {Real.sqrt Δ,-Real.sqrt Δ})
    · intro x hx
      have h' := hForm x hx
      have hEx : (c*x+d)^2 = Δ := by dsimp [Δ]; linarith
      have hPos : 0 ≤ Δ := hEx ▸ sq_nonneg _
      rw [←Real.sq_sqrt hPos] at hEx
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hEx
    · exact ((Set.finite_singleton _).insert _).countable.preimage hInj

/-- When a nonempty open arc of a developed horocycle projects into the
unit horocycle of the actual origin cusp, one deck translate identifies
the entire developed horocycle and all its height ratios. -/
theorem origin_horocycle_level_is_actual_deck_translate (Γ : SurfaceGroup)
    (a B : PSL2) (H η₀ η₁ : ℝ) (hH : 0 < H) (hη : η₀ < η₁)
    (hArc : ∀ x ∈ Ioo η₀ η₁,
      projection Γ (B • horizontalAt H hH x) ∈
        range (fun w : ℝ => projection Γ (a • horizontalAt 1 one_pos w))) :
    ∃ γ : Deck Γ, ∀ z : ℍ,
      H / (B⁻¹ • z).im = 1 / ((a⁻¹*(γ : PSL2)⁻¹) • z).im := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let E (γ : Deck Γ) := {x : ℝ | ((a⁻¹*(γ:PSL2)⁻¹*B) • horizontalAt H hH x).im = 1}
  have hArcCover : Ioo η₀ η₁ ⊆ ⋃ γ : Deck Γ, E γ := by
    intro x hx
    obtain ⟨w,hw⟩ := hArc x hx
    obtain ⟨γ,hγ⟩ := (projection_eq_iff Γ _ _).mp hw
    refine mem_iUnion.mpr ⟨γ,?_⟩
    change ((a⁻¹*(γ:PSL2)⁻¹*B) • horizontalAt H hH x).im = 1
    change (γ:PSL2) • (a • horizontalAt 1 one_pos w) = B • horizontalAt H hH x at hγ
    rw [mul_smul,mul_smul,←hγ,inv_smul_smul,inv_smul_smul]
    rfl
  by_contra hNo
  have hCount (γ : Deck Γ) : (E γ).Countable := by
    rcases horocycle_intersection_countable_or_height_rescaled (a⁻¹*(γ:PSL2)⁻¹*B) H hH with h | h
    · exact h
    · exfalso
      apply hNo
      refine ⟨γ,fun z => ?_⟩
      have he := h (B⁻¹ • z)
      rw [mul_smul,smul_inv_smul] at he
      rw [he,div_div_eq_mul_div,one_mul]
  have hICount : (Ioo η₀ η₁).Countable := (Set.countable_iUnion hCount).mono hArcCover
  have hf : volume (Ioo η₀ η₁) = 0 := hICount.measure_zero _
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero,sub_nonpos] at hf
  exact not_le_of_gt hη hf


/-- The first adjacent BC triangle's third origin level is supplied by
one actual deck translate of the same normalized origin cusp of this
finite realization. -/
theorem old_opening_adjacent_origin_level_mem_deck_orbit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let V := oldOpeningAdjacentVertex t.val
    let B := R.geometry.atlas.chart V
    let L := finiteOriginScale t.val
    let H := (horocycleData (fun j => L * vertexLambdas (.inl t.val) V j)).2.2
    ∃ γ : Deck Γ, ∀ z : ℍ,
      H / (B⁻¹ • z).im = 1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let V := oldOpeningAdjacentVertex t.val
  let B := R.geometry.atlas.chart V
  let L := finiteOriginScale t.val
  let H := (horocycleData (fun j => L * vertexLambdas (.inl t.val) V j)).2.2
  have hL : 0 < L := WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hp (j : Fin 3) : 0 < vertexLambdas (.inl t.val) V j :=
    WP.V5.Brownian.BC.VertexRoot.vertexLambdas_positive (.inl t.val) t.property V j
  have hH : 0 < H :=
    div_pos (mul_pos (mul_pos hL (hp 1)) (mul_pos hL (hp 2)))
      (mul_pos (Real.sqrt_pos.2 (by norm_num)) (mul_pos hL (hp 0)))
  let η := min (1/2:ℝ) (H^2/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (sq_pos_of_pos hH))
  change ∃ γ : Deck Γ, ∀ z : ℍ, H / (B⁻¹ • z).im = 1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im
  apply origin_horocycle_level_is_actual_deck_translate Γ a B H 0 η hH hη
  intro x hx
  let z := horizontalAt H hH x
  have hx₀ : 0 < x := hx.1
  have hx₁ : x < 1/2 := hx.2.trans_le (min_le_left _ _)
  have hx₂ : x < H^2/2 := hx.2.trans_le (min_le_right _ _)
  have hz : z ∈ triangleRegion := by
    unfold triangleRegion closedSemiIdealTriangle
    simp only [mem_ofPred_eq,Real.cos_pi,Real.cos_zero]
    change 1/2+(1/2:ℝ)*(-1) ≤ x ∧ x ≤ 1/2+(1/2:ℝ)*1 ∧
      (1/2:ℝ)^2 ≤ (x-1/2)^2+H^2
    exact ⟨by linarith,by linarith,by nlinarith [sq_nonneg x]⟩
  let p : Triangle := ⟨z,hz⟩
  have hpHor : p ∈ pieceOriginHorocycle (.inl t.val) V L := by
    unfold pieceOriginHorocycle
    have hV : vertexAngles (.inl t.val) V = some (openingHeadAngles t.val) :=
      old_opening_adjacent_vertex_angles t.val hN
    rw [hV]
    exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hpMem : pieceMap (.inl t.val) R.geometry.regular.metric V p ∈
      finiteOriginHorocycle t.val R.geometry.regular.metric :=
    mem_iUnion.mpr ⟨V,p,hpHor,rfl⟩
  have hImage : R.geometry.isometry (pieceMap (.inl t.val) R.geometry.regular.metric V p) ∈
      R.geometry.isometry '' finiteOriginHorocycle t.val R.geometry.regular.metric :=
    ⟨_,hpMem,rfl⟩
  rw [R.origin_normalization,R.geometry.onPieces] at hImage
  exact hImage


/-- In the actual old target root tile this frame puts the left
endpoint representing the unchanged origin at infinity. -/
def oldOpeningOriginFrame : SL(2,ℝ) :=
  ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩

private def rootOriginQuarterTurnInv : SL(2,ℝ) :=
  ⟨!![0,1;-1,0],by norm_num [Matrix.det_fin_two]⟩

private theorem rootOriginQuarterTurn_inverse :
    oldOpeningOriginFrame⁻¹ = rootOriginQuarterTurnInv := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (!![0,-1;1,0] * !![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℝ) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]

/-- The two coordinates and squared norm in the unchanged origin frame. -/
theorem root_origin_turn_form (z : ℍ) :
    (oldOpeningOriginFrame • z).re = -z.re/(z.re^2+z.im^2) ∧
    (oldOpeningOriginFrame • z).im = z.im/(z.re^2+z.im^2) ∧
    Complex.normSq ((oldOpeningOriginFrame • z : ℍ) : ℂ) = 1/(z.re^2+z.im^2) := by
  have hM : ((oldOpeningOriginFrame • z : ℍ) : ℂ) = -(1:ℂ)/(z:ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [oldOpeningOriginFrame]
  have hSq : Complex.normSq (z:ℂ) = z.re^2+z.im^2 := by
    rw [Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = _
    ring
  refine ⟨?_,?_,?_⟩
  · change (((oldOpeningOriginFrame • z : ℍ) : ℂ)).re = _
    rw [hM,Complex.div_re,hSq]
    simp
  · change (((oldOpeningOriginFrame • z : ℍ) : ℂ)).im = _
    rw [hM,Complex.div_im,hSq]
    simp [←neg_div]
  · rw [hM,Complex.normSq_div,Complex.normSq_neg,map_one,hSq]

private theorem root_origin_turn_inverse_height (z : ℍ) :
    (((QuotientGroup.mk oldOpeningOriginFrame : PSL2)⁻¹) • z).im =
      z.im / (z.re^2+z.im^2) := by
  rw [←QuotientGroup.mk_inv,rootOriginQuarterTurn_inverse]
  change (rootOriginQuarterTurnInv • z).im = _
  rw [sl_horizontal_height]
  simp only [rootOriginQuarterTurnInv,Matrix.SpecialLinearGroup.coe_mk,Matrix.of_apply,
    Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,neg_one_mul,add_zero,
    neg_sq]

/-- One physical origin lift supplies the actual left lower-rib ratio,
in the original unit-width root-leaf frame. -/
theorem old_opening_left_origin_level_mem_deck_orbit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let D := Real.sqrt 2 / finiteOriginScale t.val
    ∃ γ : Deck Γ, ∀ z : ℍ,
      (z.re^2+z.im^2)/(D*z.im) = 1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let s := finiteOriginScale t.val
  let D := Real.sqrt 2 / s
  let H := 1/D
  let B : PSL2 := QuotientGroup.mk oldOpeningOriginFrame
  have hs : 0 < s := WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 < H := one_div_pos.mpr hD
  let η := min (1/2:ℝ) (H^2/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (sq_pos_of_pos hH))
  have hArc (x : ℝ) (hx : x ∈ Ioo (-η) 0) :
      projection Γ (B • horizontalAt H hH x) ∈
        range (fun u : ℝ => projection Γ (a • horizontalAt 1 one_pos u)) := by
    let y := B • horizontalAt H hH x
    obtain ⟨hyR,hyI,hyN⟩ := root_origin_turn_form (horizontalAt H hH x)
    change y.re = -x/(x^2+H^2) at hyR
    change y.im = H/(x^2+H^2) at hyI
    change Complex.normSq (y:ℂ) = 1/(x^2+H^2) at hyN
    have hNeg : 0 < -x := neg_pos.mpr hx.2
    have hSmall : -x < H^2/2 := (neg_lt_neg hx.1).trans_le (by
      simpa only [neg_neg] using min_le_right (1/2:ℝ) (H^2/2))
    have hHalf : -x < 1/2 := (neg_lt_neg hx.1).trans_le (by
      simpa only [neg_neg] using min_le_left (1/2:ℝ) (H^2/2))
    have hDen : 0 < x^2+H^2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hH)
    have hyC : y.re ≤ Complex.normSq (y:ℂ) := by
      rw [hyR,hyN]
      exact div_le_div_of_nonneg_right (by linarith) hDen.le
    have hYSq : Complex.normSq (y:ℂ) = y.re^2+y.im^2 := by
      rw [Complex.normSq_apply]
      change y.re*y.re+y.im*y.im = _
      ring
    have hy : y ∈ triangleRegion := by
      unfold triangleRegion closedSemiIdealTriangle
      simp only [mem_ofPred_eq,Real.cos_zero,Real.cos_pi]
      refine ⟨?_,?_,?_⟩
      · rw [hyR]
        exact (by norm_num : (1/2:ℝ)+1/2*(-1) = 0).symm ▸ (div_nonneg hNeg.le hDen.le)
      · rw [hyR]
        apply (div_le_iff₀ hDen).mpr
        nlinarith [sq_nonneg x,(sq_pos_of_pos hH)]
      · rw [hYSq] at hyC
        nlinarith only [hyC]
    let p : Triangle := ⟨y,hy⟩
    let v := rootVertex (.inl t.val)
    have hp : p ∈ pieceOriginHorocycle (.inl t.val) v s := by
      have hV : vertexAngles (.inl t.val) v = none := rfl
      have hLam : vertexLambdas (.inl t.val) v 0 = 1 := by
        change incomingLambda (.inl t.val) v = 1
        simp [incomingLambda,incomingLabel,v,rootVertex]
      simp only [pieceOriginHorocycle,hV,ite_true,mem_ofPred_eq,hLam,mul_one]
      left
      change y.re^2 + y.im^2 = D * y.im
      rw [←hYSq,hyI,hyN]
      rw [←mul_div_assoc,show D*H=1 by dsimp [H]; field_simp [hD.ne']]
    have hQ : R.geometry.isometry (pieceMap (.inl t.val) R.geometry.regular.metric v p) ∈
        R.geometry.isometry '' finiteOriginHorocycle t.val R.geometry.regular.metric :=
      ⟨_,mem_iUnion.mpr ⟨v,p,hp,rfl⟩,rfl⟩
    rw [R.origin_normalization,R.geometry.onPieces] at hQ
    change projection Γ (R.geometry.atlas.chart (rootVertex _) • y) ∈ _ at hQ
    rw [R.geometry.atlas.root_chart,one_smul] at hQ
    exact hQ
  obtain ⟨γ,hγ⟩ := origin_horocycle_level_is_actual_deck_translate Γ a B H (-η) 0 hH
    (neg_lt_zero.mpr hη) hArc
  refine ⟨γ,fun z => ?_⟩
  have he := hγ z
  change H / (((QuotientGroup.mk oldOpeningOriginFrame : PSL2)⁻¹) • z).im = _ at he
  rw [root_origin_turn_inverse_height,div_div_eq_mul_div] at he
  change (z.re^2+z.im^2)/(D*z.im) = _
  rw [←he]
  dsimp [H]
  ring

private theorem leaf_translation_lower_origin_shift (z : ℍ) :
    (leafTranslation⁻¹ • z).re = z.re-1 ∧ (leafTranslation⁻¹ • z).im = z.im := by
  let T : SL(2,ℝ) := ⟨!![1,-1;0,1],by norm_num [Matrix.det_fin_two]⟩
  have hT : leafTranslationSL⁻¹ = T := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (!![1,1;0,1] * !![1,-1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [leafTranslation,←QuotientGroup.mk_inv,hT]
  have hU : ((T • z : ℍ):ℂ) = (z:ℂ)-1 := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [T,sub_eq_add_neg]
  refine ⟨?_,?_⟩
  · change (((T • z : ℍ):ℂ)).re = _
    rw [hU]
    simp
  · change (((T • z : ℍ):ℂ)).im = _
    rw [hU]
    simp

/-- Both root sides read actual translates of the same physical origin
horocycle. The root cusp translation sends the left translate to the right. -/
theorem old_opening_both_root_origin_levels_mem_deck_orbit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let D := Real.sqrt 2 / finiteOriginScale t.val
    ∃ γ₀ γ₁ : Deck Γ, ∀ z : ℍ,
      (z.re^2+z.im^2)/(D*z.im) = 1 / ((a⁻¹*(γ₀:PSL2)⁻¹) • z).im ∧
      ((z.re-1)^2+z.im^2)/(D*z.im) = 1 / ((a⁻¹*(γ₁:PSL2)⁻¹) • z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  have hL : IsLeaf (.inl t.val) (rootVertex _) := rfl
  have hT : leafTranslation ∈ Deck Γ := by
    change leafTranslation ∈ holonomyGroup R.geometry.atlas
    apply Subgroup.subset_closure
    refine ⟨rootVertex _,hL,?_⟩
    rw [foldGenerator,R.geometry.atlas.root_chart,inv_one,mul_one,one_mul]
  let τ : Deck Γ := ⟨leafTranslation,hT⟩
  obtain ⟨γ,hγ⟩ := old_opening_left_origin_level_mem_deck_orbit t R
  refine ⟨γ,τ*γ,fun z => ⟨hγ z,?_⟩⟩
  have h := hγ (leafTranslation⁻¹ • z)
  obtain ⟨hRe,hIm⟩ := leaf_translation_lower_origin_shift z
  rw [←mul_smul] at h
  simpa only [hRe,hIm,Subgroup.coe_mul,mul_inv_rev,mul_assoc,τ] using h


open WP.V5.CuspOpening

open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- In the unchanged origin frame, the actual relative change of target
side pairing is the parabolic shift by `-d`. Both matrices are the
normalized old and positive pairings of Appendix O. -/
theorem opening_origin_relative_pairing (d : ℝ) :
    oldOpeningOriginFrame * ((openingMatrix 0)⁻¹ * openingMatrix d) *
        oldOpeningOriginFrame⁻¹ = unipotent (-d) := by
  rw [opening_matrix_zero_unipotent,rootOriginQuarterTurn_inverse]
  have hInv : (unipotent 1)⁻¹ = unipotent (-1) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (!![1,1;0,1] * !![1,-1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [hInv]
  apply Subtype.ext
  change (!![0,-1;1,0] * (!![1,-1;0,1] * !![1+d,1;d,1]) * !![0,1;-1,0] :
    Matrix (Fin 2) (Fin 2) ℝ) = !![1,-d;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oldOpeningOriginFrame,rootOriginQuarterTurnInv,unipotent,openingMatrix,
      Matrix.mul_apply,Fin.sum_univ_two]

/-- Substituting the positive pairing in a single positively oriented
origin side cycle adds exactly `d` to its horizontal translation
period. This computes the replacement, retaining the other side
cycle word `Q` literally. -/
theorem opening_origin_cycle_period_after_pairing (d b : ℝ) (Q : SL(2,ℝ))
    (hQ : oldOpeningOriginFrame * ((openingMatrix 0)⁻¹ * Q) *
      oldOpeningOriginFrame⁻¹ = unipotent b) :
    oldOpeningOriginFrame * ((openingMatrix d)⁻¹ * Q) *
      oldOpeningOriginFrame⁻¹ = unipotent (b + d) := by
  have hCorr := congrArg Inv.inv (opening_origin_relative_pairing d)
  have hInv : (unipotent (-d))⁻¹ = unipotent d := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (!![1,-d;0,1] * !![1,d;0,1] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [hInv] at hCorr
  have hCorr' : oldOpeningOriginFrame * ((openingMatrix d)⁻¹ * openingMatrix 0) *
        oldOpeningOriginFrame⁻¹ = unipotent d := by
    rw [←hCorr]
    group
  have hMul : unipotent d * unipotent b = unipotent (b+d) := by
    apply Subtype.ext
    change (!![1,d;0,1] * !![1,b;0,1] : Matrix (Fin 2) (Fin 2) ℝ) = !![1,b+d;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unipotent,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  calc
    _ = (oldOpeningOriginFrame * ((openingMatrix d)⁻¹ * openingMatrix 0) *
          oldOpeningOriginFrame⁻¹) *
        (oldOpeningOriginFrame * ((openingMatrix 0)⁻¹ * Q) *
          oldOpeningOriginFrame⁻¹) := by group
    _ = _ := by rw [hCorr',hQ,hMul]

/-- The full added wedge between the true BMZ ribs meets the old
normalized origin horocycle in exactly one horizontal interval of
width `d`, at its original height in the original origin frame. The
horocycle here is an actual lift of the original unit origin of `R`. -/
theorem old_opening_wedge_on_actual_origin_horocycle (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (d : ℝ) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let b := Real.sqrt 2 / finiteOriginScale t.val
    ∃ γ : Deck Γ,
      (fun z : ℍ => oldOpeningOriginFrame • z) ''
        {z : ℍ | (z.re ≤ 0 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re) ∧
          1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im = 1} =
      {w : ℍ | w.re ∈ Icc 0 d ∧ w.im = b⁻¹} := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let b := Real.sqrt 2 / finiteOriginScale t.val
  have hb : 0 < b := div_pos (by positivity)
    (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t)
  obtain ⟨γ,hγ⟩ := old_opening_left_origin_level_mem_deck_orbit t R
  refine ⟨γ,?_⟩
  have hMem (z : ℍ) :
      (z.re ≤ 0 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re) ∧
        1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im = 1 ↔
      (oldOpeningOriginFrame • z).re ∈ Icc 0 d ∧ (oldOpeningOriginFrame • z).im = b⁻¹ := by
    have hSq : 0 < z.re^2+z.im^2 := by positivity
    rw [(root_origin_turn_form z).1,(root_origin_turn_form z).2.1, mem_Icc,
      le_div_iff₀ hSq,div_le_iff₀ hSq,zero_mul,neg_nonneg,←hγ z,
      div_eq_iff (mul_pos hb z.im_pos).ne',one_mul,div_eq_iff hSq.ne']
    change ((z.re ≤ 0 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re) ∧
      z.re^2+z.im^2=b*z.im) ↔
      ((z.re ≤ 0 ∧ -z.re ≤ d*(z.re^2+z.im^2)) ∧
      z.im=b⁻¹*(z.re^2+z.im^2))
    constructor
    · rintro ⟨⟨hx,hD⟩,hh⟩
      refine ⟨⟨hx,by linarith only [hD]⟩,?_⟩
      rw [hh,←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
    · rintro ⟨⟨hx,hD⟩,hh⟩
      refine ⟨⟨hx,by linarith only [hD]⟩,?_⟩
      calc
        _ = b*(b⁻¹*(z.re^2+z.im^2)) := by rw [←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
        _ = b*z.im := congrArg (fun r => b*r) hh.symm
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (hMem z).mp hz
  · intro hw
    let z := oldOpeningOriginFrame⁻¹ • w
    have hz : oldOpeningOriginFrame • z = w := smul_inv_smul _ _
    exact ⟨z,(hMem z).mpr (hz.symm ▸ hw),hz⟩

private theorem unit_parabolic_conjugation_of_height_scaling (A : SL(2,ℝ))
    {b : ℝ} (hb : 0 < b) (h : ∀ z : ℍ, (A • z).im = z.im/b) :
    A * unipotent 1 * A⁻¹ = unipotent b⁻¹ := by
  have hDen (y : ℝ) (hy : 0 < y) : (A 1 1)^2+(A 1 0*y)^2 = b := by
    have hAt := h (horizontalAt y hy 0)
    rw [sl_horizontal_height] at hAt
    change y/((A 1 0*0+A 1 1)^2+(A 1 0*y)^2) = y/b at hAt
    rw [mul_zero,zero_add] at hAt
    have hNe : (A 1 1)^2+(A 1 0*y)^2 ≠ 0 := by
      intro hZero
      rw [hZero,div_zero] at hAt
      exact (div_pos hy hb).ne' hAt.symm
    have hh := (div_eq_div_iff hNe hb.ne').mp hAt
    exact (mul_left_cancel₀ hy.ne' hh).symm
  have hc : A 1 0 = 0 := by
    have h₁ := hDen 1 (by norm_num)
    have h₂ := hDen 2 (by norm_num)
    have hsq : (A 1 0)^2 = 0 := by nlinarith only [h₁,h₂]
    by_contra hn
    exact (ne_of_gt (sq_pos_of_ne_zero hn)) hsq
  have hd : (A 1 1)^2 = b := by simpa [hc] using hDen 1 (by norm_num)
  have hDet : A 0 0 * A 1 1 = 1 := by
    have h' : A.val.det = 1 := A.property
    rw [Matrix.det_fin_two] at h'
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at h'
    rwa [hc,mul_zero,sub_zero] at h'
  have hDiag : A 0 0 = b⁻¹ * A 1 1 := by
    rw [←div_eq_inv_mul]
    apply (eq_div_iff hb.ne').mpr
    rw [←hd,pow_two,←mul_assoc,hDet,one_mul]
  have hComm : A * unipotent 1 = unipotent b⁻¹ * A := by
    apply Subtype.ext
    change A.val * !![1,1;0,1] = !![1,b⁻¹;0,1] * A.val
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,hc]
    linarith only [hDiag]
  rw [hComm,mul_assoc,mul_inv_cancel,mul_one]

/-- In the actual old root frame the developed lift of the origin cusp
has horizontal period `1/b`, where `b` is this exact root horocycle's
Euclidean diameter. The lifting sign does not change the shift. -/
theorem old_opening_origin_cusp_period_in_frame (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let b := Real.sqrt 2 / finiteOriginScale t.val
    let κ := R.cusps.atlas.generator (R.cusps.labels i)
    ∃ γ : R.cusps.lift.group,
      let p := γ*κ*γ⁻¹
      oldOpeningOriginFrame * (p:SL(2,ℝ)) * oldOpeningOriginFrame⁻¹ = unipotent b⁻¹ ∨
      oldOpeningOriginFrame * (p:SL(2,ℝ)) * oldOpeningOriginFrame⁻¹ = -unipotent b⁻¹ := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let j := R.cusps.labels i
  let a := R.cusps.atlas.scaling j
  let κ := R.cusps.atlas.generator j
  let b := Real.sqrt 2 / finiteOriginScale t.val
  have hb : 0 < b := div_pos (by positivity)
    (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t)
  obtain ⟨γ,hγ⟩ := old_opening_left_origin_level_mem_deck_orbit t R
  let γSL := R.cusps.lift.equivalence.symm γ
  refine ⟨γSL,?_⟩
  let B := (γ:PSL2)*(QuotientGroup.mk a:PSL2)
  let A := oldOpeningOriginFrame * (γSL:SL(2,ℝ)) * a
  have hProj : (QuotientGroup.mk (γSL:SL(2,ℝ)):PSL2) = (γ:PSL2) := by
    rw [R.cusps.lift.projects]
    exact congrArg Subtype.val (R.cusps.lift.equivalence.apply_symm_apply γ)
  have hA (z : ℍ) : A • z = oldOpeningOriginFrame • (B • z) := by
    change (QuotientGroup.mk A : PSL2) • z =
      (QuotientGroup.mk oldOpeningOriginFrame : PSL2) • (B • z)
    simp only [A,B,QuotientGroup.mk_mul,hProj,mul_smul]
  have hScale (z : ℍ) : (A • z).im = z.im/b := by
    let w := B • z
    have hInv : ((QuotientGroup.mk a:PSL2)⁻¹*(γ:PSL2)⁻¹) • w = z := by
      dsimp only [w,B]
      rw [mul_smul,mul_smul,inv_smul_smul,inv_smul_smul]
    have hRatio : (w.re^2+w.im^2)/(b*w.im) = 1/z.im := (hγ w).trans (by rw [hInv])
    have hInj : 1/(b*(oldOpeningOriginFrame • w).im) = 1/z.im := by
      rw [(root_origin_turn_form w).2.1,←hRatio]
      field_simp
    have hEq := (div_eq_div_iff (mul_pos hb (oldOpeningOriginFrame • w).im_pos).ne'
      z.im_ne_zero).mp hInj
    rw [hA]
    exact (eq_div_iff hb.ne').mpr (by simpa only [one_mul,mul_comm] using hEq.symm)
  have hPeriod := unit_parabolic_conjugation_of_height_scaling A hb hScale
  have hκ := WP.V5.Spectral.UniformCusps.generator_signed_frame R.cusps j
  change a⁻¹*(κ:SL(2,ℝ))*a = unipotent 1 ∨
    a⁻¹*(κ:SL(2,ℝ))*a = -unipotent 1 at hκ
  let p := γSL*κ*γSL⁻¹
  have hConj : oldOpeningOriginFrame*(p:SL(2,ℝ))*oldOpeningOriginFrame⁻¹ =
      A*(a⁻¹*(κ:SL(2,ℝ))*a)*A⁻¹ := by
    change oldOpeningOriginFrame*((γSL:SL(2,ℝ))*(κ:SL(2,ℝ))*(γSL:SL(2,ℝ))⁻¹)*
      oldOpeningOriginFrame⁻¹ = _
    dsimp only [A]
    group
  change oldOpeningOriginFrame*(p:SL(2,ℝ))*oldOpeningOriginFrame⁻¹ = unipotent b⁻¹ ∨
    oldOpeningOriginFrame*(p:SL(2,ℝ))*oldOpeningOriginFrame⁻¹ = -unipotent b⁻¹
  rw [hConj]
  rcases hκ with hκ|hκ
  · exact .inl (by rw [hκ,hPeriod])
  · exact .inr (by rw [hκ,mul_neg,neg_mul,hPeriod])

/-- The actual geodesic ray from the finite stem vertex toward the left
ideal endpoint, read as a vertical ray in the left origin frame. -/
def oldOpeningLeftRibAt (v : ℍ) : Set ℍ :=
  {z | (oldOpeningOriginFrame • z).re = (oldOpeningOriginFrame • v).re ∧
    (oldOpeningOriginFrame • v).im ≤ (oldOpeningOriginFrame • z).im}

private def reflectOldOpeningRoot (z : ℍ) : ℍ := ⟨⟨1-z.re,z.im⟩,z.im_pos⟩

/-- The corresponding right ray toward the other physical ideal origin. -/
def oldOpeningRightRibAt (v : ℍ) : Set ℍ :=
  reflectOldOpeningRoot '' oldOpeningLeftRibAt (reflectOldOpeningRoot v)

theorem mem_old_opening_left_rib_at_iff (v z : ℍ) (hv : v.re = 1/2) :
    z ∈ oldOpeningLeftRibAt v ↔ (z:ℂ) ∈ lowerLeafArc v.im := by
  let x := z.re
  let y := z.im
  let h := v.im
  let c := lowerArcCenter h
  let q := x^2+y^2
  have hy : 0 < y := z.im_pos
  have hh : 0 < h := v.im_pos
  have hc : 0 < c := by dsimp [c,lowerArcCenter]; positivity
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy)
  obtain ⟨hvr,hvi,_⟩ := root_origin_turn_form v
  rw [hv] at hvr hvi
  have hVC : (1/2:ℝ)^2+v.im^2 = c := by dsimp [c,h,lowerArcCenter]; ring
  rw [hVC] at hvr hvi
  obtain ⟨hzr,hzi,_⟩ := root_origin_turn_form z
  change (oldOpeningOriginFrame • z).re = (oldOpeningOriginFrame • v).re ∧
    (oldOpeningOriginFrame • v).im ≤ (oldOpeningOriginFrame • z).im ↔
    (z:ℂ) ∈ lowerLeafArc h
  rw [hzr,hzi,hvr,hvi]
  change (-x/q = -(1/2:ℝ)/c ∧ h/c ≤ y/q) ↔
    (x ∈ Icc 0 (1/2:ℝ) ∧ 0 ≤ y ∧ (x-c)^2+y^2=c^2)
  have hVert : -x/q = -(1/2:ℝ)/c ↔ q = 2*c*x := by
    rw [div_eq_div_iff hq.ne' hc.ne']
    constructor <;> intro he <;> nlinarith only [he]
  rw [hVert]
  have hCircle : (x-c)^2+y^2=c^2 ↔ q=2*c*x := by
    dsimp [q]
    constructor <;> intro he <;> nlinarith only [he]
  rw [hCircle]
  have hAlong (he : q = 2*c*x) : h/c ≤ y/q ↔ x ≤ 1/2 := by
    have hx : 0 < x := pos_of_mul_pos_right (he ▸ hq) (mul_nonneg (by norm_num) hc.le)
    have hCut : h*q ≤ y*c ↔ 2*h*x ≤ y := by
      rw [he,show h*(2*c*x) = (2*h*x)*c by ring]
      simpa only [mul_comm c] using (mul_le_mul_iff_right₀ hc : c*(2*h*x) ≤ c*y ↔ 2*h*x ≤ y)
    have hSquare : (2*h*x)^2-y^2 = (4*c*x)*(x-1/2) := by
      dsimp [q] at he
      dsimp [c,lowerArcCenter] at he ⊢
      nlinarith only [he]
    rw [div_le_div_iff₀ hc hq,hCut,←sq_le_sq₀ (by positivity : 0 ≤ 2*h*x) hy.le,
      ←sub_nonpos,hSquare,←mul_zero (4*c*x),mul_le_mul_iff_right₀ (by positivity : 0 < 4*c*x),sub_nonpos]
  constructor
  · rintro ⟨he,hRay⟩
    have hx : 0 < x := pos_of_mul_pos_right (he ▸ hq) (mul_nonneg (by norm_num) hc.le)
    exact ⟨⟨hx.le,(hAlong he).mp hRay⟩,hy.le,he⟩
  · rintro ⟨hx,_,he⟩
    exact ⟨he,(hAlong he).mpr hx.2⟩

theorem mem_old_opening_right_rib_at_iff (v z : ℍ) (hv : v.re = 1/2) :
    z ∈ oldOpeningRightRibAt v ↔ (z:ℂ) ∈ lowerLeafArcRight v.im := by
  have hV : reflectOldOpeningRoot v = v := by
    apply UpperHalfPlane.ext_re_im
    · change 1-v.re=v.re
      linarith
    · rfl
  rw [oldOpeningRightRibAt,hV]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(w:ℂ),(mem_old_opening_left_rib_at_iff v w hv).mp hw,rfl⟩
  · rintro ⟨w,hw,he⟩
    have hi := congrArg (fun q : ℂ => q.im) he
    change w.im = z.im at hi
    let w' : ℍ := ⟨w,hi.symm ▸ z.im_pos⟩
    refine ⟨w',(mem_old_opening_left_rib_at_iff v w' hv).mpr hw,?_⟩
    exact UpperHalfPlane.coe_injective he

/-- The physical geodesic rays on the upper half-plane reach the exact
same greatest height. The attaining witnesses lie above height zero. -/
theorem old_opening_rib_height_isGreatest (v : ℍ) (hv : v.re = 1/2) :
    IsGreatest (UpperHalfPlane.im '' (oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v))
      (normalizedLeafHeight v.im) := by
  let m := normalizedLeafHeight v.im
  have hm : 0 < m := by
    unfold m normalizedLeafHeight
    split
    · exact v.im_pos
    · unfold lowerArcCenter
      positivity
  have hBase := normalized_leaf_height_isGreatest v.im_pos.le
  constructor
  · obtain ⟨w,hw,he⟩ := hBase.1
    have hw' : 0 < w.im := he.symm ▸ hm
    let z : ℍ := ⟨w,hw'⟩
    refine ⟨z,?_,he⟩
    rcases hw with hw | hw
    · exact Or.inl ((mem_old_opening_left_rib_at_iff v z hv).mpr hw)
    · exact Or.inr ((mem_old_opening_right_rib_at_iff v z hv).mpr hw)
  · rintro _ ⟨z,hz,rfl⟩
    refine hBase.2 ⟨(z:ℂ),?_,rfl⟩
    rcases hz with hz | hz
    · exact Or.inl ((mem_old_opening_left_rib_at_iff v z hv).mp hz)
    · exact Or.inr ((mem_old_opening_right_rib_at_iff v z hv).mp hz)

end WP.V5.Brownian.BC.OpeningHead
