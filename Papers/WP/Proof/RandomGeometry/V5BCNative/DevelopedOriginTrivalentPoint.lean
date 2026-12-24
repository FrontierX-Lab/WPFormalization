import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites

/-! The equidistant point of the three original sites of each actual
cubic tile, with its location in the literal developed atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot
open WP.V5.Local WP.V5.Local.Representation

private theorem cubic_corner_geometry (α β : ℝ) (h₁ : 0 < α) (h₂ : 0 < β)
    (hSum : α+β < Real.pi) :
    let p := Real.sin α / Real.sin (α+β)
    let q := Real.sin β / Real.sin (α+β)
    let x := p * Real.cos β
    let y := p * Real.sin β
    0 < y ∧ x^2+y^2 = p^2 ∧ (x-1)^2+y^2 = q^2 := by
  intro p q x y
  have ha := Real.sin_pos_of_mem_Ioo ⟨h₁,by linarith only [h₂,hSum]⟩
  have hb := Real.sin_pos_of_mem_Ioo ⟨h₂,by linarith only [h₁,hSum]⟩
  have hs := Real.sin_pos_of_mem_Ioo ⟨add_pos h₁ h₂,hSum⟩
  have hy : 0 < y := mul_pos (div_pos ha hs) hb
  have h₀ : x^2+y^2 = p^2 := by
    dsimp only [x,y]
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hRe : x-1 = -(Real.cos α*Real.sin β)/Real.sin (α+β) := by
    dsimp only [x,p]
    field_simp [hs.ne']
    rw [Real.sin_add]
    ring
  have h₃ : (x-1)^2+y^2 = q^2 := by
    rw [hRe]
    dsimp only [y,p,q]
    have he := Real.cos_sq_add_sin_sq α
    let hb' := Real.sin β
    let hAc := Real.cos α
    let hAs := Real.sin α
    let hDen := Real.sin (α+β)
    change (-(hAc*hb')/hDen)^2 + (hAs/hDen*hb')^2 = (hb'/hDen)^2
    calc
      _ = (hAc^2+hAs^2)*(hb'/hDen)^2 := by ring
      _ = _ := by rw [he,one_mul]
  exact ⟨hy,h₀,h₃⟩

/-- Every actual cubic has a unique point equidistant from its three
actual origin horocycle lifts. Its chart position is explicit, including
the obtuse case where the point lies outside the closed tile. -/
theorem actual_cubic_origin_equivalent_three_levels (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let D := R.geometry.atlas.chart v
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    ∃ (g : Fin 3 → Deck Γ) (z : ℍ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      (∀ (j : Fin 3) (w : ℍ), cubicOriginHeight L j / (((D*cubicOriginFrame j)⁻¹) • w).im =
        1/((A⁻¹*(g j:PSL2)⁻¹) • w).im) ∧
      ∀ w : ℍ, (∀ j : Fin 3, ((A⁻¹*(g j:PSL2)⁻¹) • w).im =
          ((A⁻¹*(g 2:PSL2)⁻¹) • w).im) ↔ w = D • z := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i A L D p
  let q := Real.sin ab.2 / Real.sin (ab.1+ab.2)
  let x := p*Real.cos ab.2
  let y := p*Real.sin ab.2
  obtain ⟨h₁,h₂,hSum⟩ := vertexAngles_positive (.inl t.val) t.property v ab hV
  have hSin := Real.sin_pos_of_mem_Ioo ⟨add_pos h₁ h₂,hSum⟩
  have h := cubic_corner_geometry ab.1 ab.2 h₁ h₂ hSum
  have hy : 0 < y := h.1
  let z : ℍ := ⟨⟨x,y⟩,hy⟩
  have hZ₀ : z.re^2 + z.im^2 = p^2 := h.2.1
  have hZ₁ : (z.re-1)^2 + z.im^2 = q^2 := h.2.2
  choose g hg using actual_cubic_origin_levels_in_deck_orbit t R v ab hV
  refine ⟨g,z,rfl,rfl,hg,?_⟩
  have hL (j : Fin 3) : 0 < L j :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v j)
  have hP : L 1/L 0 = p := by
    dsimp only [L,vertexLambdas]
    rw [hV]
    norm_num
    dsimp only [p]
    field_simp [(OriginLevelDictionary.actual_finiteOriginScale_positive t).ne',
      (Real.exp_pos (incomingLabel (.inl t.val) v / 2)).ne',hSin.ne',incomingLambda]
  have hQ : L 2/L 0 = q := by
    dsimp only [L,vertexLambdas]
    rw [hV]
    norm_num
    dsimp only [q]
    field_simp [(OriginLevelDictionary.actual_finiteOriginScale_positive t).ne',
      (Real.exp_pos (incomingLabel (.inl t.val) v / 2)).ne',hSin.ne',incomingLambda]
  let d := horocycleData L
  have hA : 0 < d.1 := by
    have := hL 0
    have := hL 1
    have := hL 2
    dsimp only [d,horocycleData]
    positivity
  have hB : 0 < d.2.1 := by
    have := hL 0
    have := hL 1
    have := hL 2
    dsimp only [d,horocycleData]
    positivity
  have hD₀ : d.1*d.2.2 = p^2 := by
    rw [←hP]
    dsimp only [d,horocycleData]
    field_simp [(hL 0).ne',(hL 1).ne',(hL 2).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  have hD₁ : d.2.1*d.2.2 = q^2 := by
    rw [←hQ]
    dsimp only [d,horocycleData]
    field_simp [(hL 0).ne',(hL 1).ne',(hL 2).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  intro w
  let W := D⁻¹ • w
  let r (j : Fin 3) := cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • W).im
  have hEach (j : Fin 3) : r j = 1/((A⁻¹*(g j:PSL2)⁻¹) • w).im := by
    have he := hg j w
    change cubicOriginHeight L j / (((D*cubicOriginFrame j)⁻¹) • w).im = _ at he
    simpa only [mul_inv_rev,mul_smul,r,W] using he
  have hRecip {a b : ℝ} : 1/a = 1/b ↔ a=b := by
    simp only [one_div,inv_inj]
  have hEq : (∀ j : Fin 3, ((A⁻¹*(g j:PSL2)⁻¹) • w).im =
        ((A⁻¹*(g 2:PSL2)⁻¹) • w).im) ↔ r 0 = r 2 ∧ r 1 = r 2 := by
    constructor
    · intro hh
      exact ⟨by rw [hEach,hEach,hh 0],by rw [hEach,hEach,hh 1]⟩
    · rintro ⟨h0,h1⟩ j
      apply hRecip.mp
      rw [←hEach,←hEach]
      fin_cases j
      · exact h0
      · exact h1
      · rfl
  have hLevels := cubicOriginHeight_model_ratios L hL W
  change r 0 = (W.re^2+W.im^2)/(d.1*W.im) ∧
    r 1 = ((W.re-1)^2+W.im^2)/(d.2.1*W.im) ∧ r 2 = d.2.2/W.im at hLevels
  have h0 : (W.re^2+W.im^2)/(d.1*W.im) = d.2.2/W.im ↔
      W.re^2+W.im^2 = p^2 := by
    rw [div_eq_div_iff (mul_pos hA W.im_pos).ne' W.im_pos.ne',←hD₀]
    rw [mul_comm (W.re^2+W.im^2) W.im,
      show d.2.2*(d.1*W.im) = W.im*(d.1*d.2.2) by ring]
    exact ⟨mul_left_cancel₀ W.im_pos.ne',congrArg (W.im * ·)⟩
  have h1 : ((W.re-1)^2+W.im^2)/(d.2.1*W.im) = d.2.2/W.im ↔
      (W.re-1)^2+W.im^2 = q^2 := by
    rw [div_eq_div_iff (mul_pos hB W.im_pos).ne' W.im_pos.ne',←hD₁]
    rw [mul_comm ((W.re-1)^2+W.im^2) W.im,
      show d.2.2*(d.2.1*W.im) = W.im*(d.2.1*d.2.2) by ring]
    exact ⟨mul_left_cancel₀ W.im_pos.ne',congrArg (W.im * ·)⟩
  rw [hEq,hLevels.1,hLevels.2.1,hLevels.2.2,h0,h1]
  constructor
  · rintro ⟨e₀,e₁⟩
    have hx : W.re = z.re := by nlinarith only [e₀,e₁,hZ₀,hZ₁]
    have hY : W.im = z.im := (sq_eq_sq₀ W.im_pos.le z.im_pos.le).mp (by
      rw [hx] at e₀
      linarith only [e₀,hZ₀])
    have hW : W = z := by
      apply UpperHalfPlane.ext
      exact Complex.ext hx hY
    rw [←hW,smul_inv_smul]
  · intro hh
    have hW : W = z := by rw [show W=D⁻¹ • w from rfl,hh,inv_smul_smul]
    exact hW ▸ ⟨hZ₀,hZ₁⟩

end WP.V5.Brownian.BC
