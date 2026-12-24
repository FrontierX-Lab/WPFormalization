import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.TriangleRegion
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.SidePoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicLambda.EdgeLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition

/-! The three original origin sites of an actual cubic triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead CyclicReroot
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicMargulis

/-- The three original cubic corners have normalized horocycle heights
in their rotated model frames. The input uses the physical lambdas. -/
def cubicOriginHeight (L : LambdaTriple) (j : Fin 3) : ℝ :=
  let d := horocycleData L
  if j = 0 then d.1⁻¹ else if j = 1 then d.2.1⁻¹ else d.2.2

/-- Rotate the upper ideal model vertex to the original cubic corner
indexed by 0, 1, or 2, ordered as 0, 1, and infinity. -/
def cubicOriginFrame (j : Fin 3) : PSL2 :=
  (QuotientGroup.mk triangleCycleMatrix : PSL2) ^ (2 - j.val)

private def cubicHorizontal (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ := ⟨⟨x,y⟩,hy⟩

private theorem cubicHorizontal_mem (y : ℝ) (hy : 0 < y) (x : ℝ)
    (hx : x ∈ Ioo 0 (min (1/2:ℝ) (y^2/2))) :
    cubicHorizontal y hy x ∈ triangleRegion := by
  rw [triangleRegion_iff]
  have hx₁ := hx.2.trans_le (min_le_left (1/2:ℝ) (y^2/2))
  have hx₂ := hx.2.trans_le (min_le_right (1/2:ℝ) (y^2/2))
  change 0 ≤ x ∧ x ≤ 1 ∧ x ≤ Complex.normSq ⟨x,y⟩
  rw [Complex.normSq_apply]
  change 0 ≤ x ∧ x ≤ 1 ∧ x ≤ x*x+y*y
  exact ⟨hx.1.le,by linarith only [hx₁],by nlinarith only [hx₂,sq_nonneg x,sq_nonneg y]⟩

private theorem cubicOriginFrame_zero_smul (u : ℍ) :
    cubicOriginFrame 0 • u = planeTriangleCycle (planeTriangleCycle u) := by
  rw [show cubicOriginFrame 0 =
    (QuotientGroup.mk triangleCycleMatrix : PSL2) *
      (QuotientGroup.mk triangleCycleMatrix : PSL2) by simp [cubicOriginFrame,pow_two]]
  rw [mul_smul,mk_smul,mk_smul]
  rfl

private theorem cubicOriginFrame_one_smul (u : ℍ) :
    cubicOriginFrame 1 • u = planeTriangleCycle u := by
  rw [show cubicOriginFrame 1 = (QuotientGroup.mk triangleCycleMatrix : PSL2) by
    simp [cubicOriginFrame]]
  rw [mk_smul]
  rfl

private theorem cubicOriginFrame_mem (j : Fin 3) (u : ℍ) (hu : u ∈ triangleRegion) :
    cubicOriginFrame j • u ∈ triangleRegion := by
  fin_cases j
  · change cubicOriginFrame 0 • u ∈ triangleRegion
    rw [cubicOriginFrame_zero_smul]
    exact planeTriangleCycle_mem _ (planeTriangleCycle_mem _ hu)
  · change cubicOriginFrame 1 • u ∈ triangleRegion
    rw [cubicOriginFrame_one_smul]
    exact planeTriangleCycle_mem _ hu
  · change (1:PSL2) • u ∈ triangleRegion
    rwa [one_smul]

private theorem left_cubic_horocycle (u : ℍ) :
    let z := planeTriangleCycle (planeTriangleCycle u)
    z.re^2+z.im^2 = u.im⁻¹*z.im := by
  intro z
  have h := planeTriangleCycle_im z
  change (planeTriangleCycle (planeTriangleCycle (planeTriangleCycle u))).im =
    z.im/Complex.normSq (z:ℂ) at h
  rw [planeTriangleCycle_thrice] at h
  have hn : 0 < Complex.normSq (z:ℂ) := Complex.normSq_pos.mpr z.ne_zero
  have he := (eq_div_iff hn.ne').mp h
  have hre : z.re^2+z.im^2 = Complex.normSq (z:ℂ) := by
    rw [Complex.normSq_apply]
    change z.re^2+z.im^2 = z.re*z.re+z.im*z.im
    ring
  rw [hre,inv_mul_eq_div]
  exact (eq_div_iff u.im_pos.ne').mpr (by simpa only [mul_comm] using he)

private theorem right_cubic_horocycle (u : ℍ) :
    let z := planeTriangleCycle u
    (z.re-1)^2+z.im^2 = u.im⁻¹*z.im := by
  intro z
  have he : (z:ℂ)-1 = -1/(u:ℂ) := by
    rw [coe_planeTriangleCycle]
    field_simp [u.ne_zero]
    ring
  have hn : Complex.normSq ((z:ℂ)-1) = 1/Complex.normSq (u:ℂ) := by
    rw [he,Complex.normSq_div,Complex.normSq_neg,map_one]
  have hre : (z.re-1)^2+z.im^2 = Complex.normSq ((z:ℂ)-1) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
      UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    ring
  rw [hre,hn,planeTriangleCycle_im]
  field_simp [u.im_pos.ne', (Complex.normSq_pos.mpr u.ne_zero).ne']

/-- Every physical origin corner of an actual finite tile is a deck
translate of the original unit origin decoration. The two finite
corners of a folded triangle are included. -/
theorem actual_finite_origin_site_in_deck_orbit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hV : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let B := R.geometry.atlas.chart v * cubicOriginFrame j
    ∃ γ : Deck Γ, ∀ z : ℍ, cubicOriginHeight L j / (B⁻¹ • z).im =
      1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let s := finiteOriginScale t.val
  let L : LambdaTriple := fun k => s * vertexLambdas (.inl t.val) v k
  let H := cubicOriginHeight L j
  let B := R.geometry.atlas.chart v * cubicOriginFrame j
  have hs : 0 < s := WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hL (k : Fin 3) : 0 < L k := mul_pos hs
    (WP.V5.Brownian.BC.VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hH : 0 < H := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> norm_num [H,cubicOriginHeight,horocycleData] <;> positivity
  let η := min (1/2:ℝ) (H^2/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (sq_pos_of_pos hH))
  change ∃ γ : Deck Γ, ∀ z : ℍ, H/(B⁻¹ • z).im = 1/((a⁻¹*(γ:PSL2)⁻¹) • z).im
  apply origin_horocycle_level_is_actual_deck_translate Γ a B H 0 η hH hη
  intro x hx
  let u := cubicHorizontal H hH x
  let z := cubicOriginFrame j • u
  have hz : z ∈ triangleRegion := cubicOriginFrame_mem j u (cubicHorizontal_mem H hH x hx)
  let p : Triangle := ⟨z,hz⟩
  have hp : p ∈ pieceOriginHorocycle (.inl t.val) v s := by
    let d := if vertexAngles (.inl t.val) v = none then
      (Real.sqrt 2 / L 0,Real.sqrt 2 / L 0,(0:ℝ)) else horocycleData L
    have hD : d.1 = (horocycleData L).1 ∧ d.2.1 = (horocycleData L).2.1 := by
      by_cases hLeaf : vertexAngles (.inl t.val) v = none
      · have hConst (k : Fin 3) : L k = L 0 := by simp [L,vertexLambdas,hLeaf]
        dsimp only [d]
        rw [ite_eq_left hLeaf]
        simp only [horocycleData,hConst 1,hConst 2]
        constructor <;> field_simp [(hL 0).ne']
      · simp [d,hLeaf]
    change z.re^2+z.im^2 = d.1*z.im ∨
      (z.re-1)^2+z.im^2 = d.2.1*z.im ∨
      (vertexAngles (.inl t.val) v).isSome ∧ z.im = d.2.2
    fin_cases j
    · left
      have hZ : z = planeTriangleCycle (planeTriangleCycle u) := cubicOriginFrame_zero_smul u
      have he : z.re^2+z.im^2 = H⁻¹*z.im := by
        rw [hZ]
        exact left_cubic_horocycle u
      have hStep : H = (horocycleData L).1⁻¹ := rfl
      rw [hStep,inv_inv,←hD.1] at he
      exact he
    · right
      left
      have hZ : z = planeTriangleCycle u := cubicOriginFrame_one_smul u
      have he : (z.re-1)^2+z.im^2 = H⁻¹*z.im := by
        rw [hZ]
        exact right_cubic_horocycle u
      have hStep : H = (horocycleData L).2.1⁻¹ := rfl
      rw [hStep,inv_inv,←hD.2] at he
      exact he
    · right
      right
      have hSome : (vertexAngles (.inl t.val) v).isSome := hV.resolve_left (by simp)
      have hLeaf : vertexAngles (.inl t.val) v ≠ none := by
        intro h
        simp [h] at hSome
      refine ⟨hSome,?_⟩
      change ((1:PSL2) • u).im = d.2.2
      rw [one_smul]
      simpa only [d,ite_eq_right hLeaf] using (show u.im = (horocycleData L).2.2 from rfl)
  have hpMem : pieceMap (.inl t.val) R.geometry.regular.metric v p ∈
      finiteOriginHorocycle t.val R.geometry.regular.metric :=
    mem_iUnion.mpr ⟨v,p,hp,rfl⟩
  have hImage : R.geometry.isometry (pieceMap (.inl t.val) R.geometry.regular.metric v p) ∈
      R.geometry.isometry '' finiteOriginHorocycle t.val R.geometry.regular.metric :=
    ⟨_,hpMem,rfl⟩
  rw [R.origin_normalization,R.geometry.onPieces] at hImage
  change projection Γ (B • u) ∈ _
  rw [show B • u = R.geometry.atlas.chart v • z by simp only [B,z,mul_smul]]
  exact hImage

/-- Each of the three physical origin sites of a cubic triangle
is an actual deck translate in the same physical upper half plane. -/
theorem actual_cubic_origin_levels_in_deck_orbit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (j : Fin 3) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let B := R.geometry.atlas.chart v * cubicOriginFrame j
    ∃ γ : Deck Γ, ∀ z : ℍ, cubicOriginHeight L j / (B⁻¹ • z).im =
      1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im :=
  actual_finite_origin_site_in_deck_orbit t R v j (.inr (by simp [hV]))

/-- The literal reciprocal heights of the three original ideal sites
in the standard triangle chart at (0,1,\infty). -/
theorem cubicOriginHeight_model_ratios (L : LambdaTriple) (hL : ∀ j, 0 < L j) (z : ℍ) :
    let d := horocycleData L
    cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • z).im =
      (z.re^2+z.im^2)/(d.1*z.im) ∧
    cubicOriginHeight L 1 / ((cubicOriginFrame 1)⁻¹ • z).im =
      ((z.re-1)^2+z.im^2)/(d.2.1*z.im) ∧
    cubicOriginHeight L 2 / ((cubicOriginFrame 2)⁻¹ • z).im = d.2.2/z.im := by
  intro d
  let u := (cubicOriginFrame 0)⁻¹ • z
  let v := (cubicOriginFrame 1)⁻¹ • z
  have h₀ : planeTriangleCycle (planeTriangleCycle u) = z := by
    rw [←cubicOriginFrame_zero_smul,show cubicOriginFrame 0 • u = z from smul_inv_smul _ _]
  have h₁ : planeTriangleCycle v = z := by
    rw [←cubicOriginFrame_one_smul,show cubicOriginFrame 1 • v = z from smul_inv_smul _ _]
  have hU := left_cubic_horocycle u
  have hV := right_cubic_horocycle v
  dsimp only at hU hV
  rw [h₀] at hU
  rw [h₁] at hV
  have hL0 := hL 0
  have hL1 := hL 1
  have hL2 := hL 2
  have hD0 : 0 < d.1 := by dsimp only [d,horocycleData]; positivity
  have hD1 : 0 < d.2.1 := by dsimp only [d,horocycleData]; positivity
  change d.1⁻¹/u.im = _ ∧ d.2.1⁻¹/v.im = _ ∧
    d.2.2 / (((1:PSL2)⁻¹) • z).im = _
  constructor
  · rw [hU]
    field_simp [hD0.ne',u.im_pos.ne',z.im_pos.ne']
  constructor
  · rw [hV]
    field_simp [hD1.ne',v.im_pos.ne',z.im_pos.ne']
  · rw [inv_one,one_smul]

private theorem cubicOriginFrame_start_side (j : Fin 3) (s : ℝ) :
    cubicOriginFrame j • sidePoint 2 s = sidePoint j s := by
  fin_cases j
  · change cubicOriginFrame 0 • sidePoint 2 s = sidePoint 0 s
    rw [cubicOriginFrame_zero_smul,planeTriangleCycle_side_two,planeTriangleCycle_side_one]
  · change cubicOriginFrame 1 • sidePoint 2 s = sidePoint 1 s
    rw [cubicOriginFrame_one_smul,planeTriangleCycle_side_two]
  · exact one_smul PSL2 _

/-- The normalized origin frame is the literal side frame of the same
triangle. Its physical orientation fixes the two endpoint sites. -/
theorem cubicOriginFrame_eq_sideFrame (j : Fin 3) :
    cubicOriginFrame j = SideDevelopment.sideFrame j := by
  apply SideDevelopment.psl_eq_of_agree_two _ _ (sidePoint 2 0) (sidePoint 2 1)
    (fun h => zero_ne_one (SideDevelopment.sidePoint_injective 2 h))
  all_goals rw [cubicOriginFrame_start_side,SideDevelopment.sideFrame_smul]

/-- In the seam frame, the reciprocal heights of the endpoint at
infinity and the opposite (third) site have this exact formula. -/
theorem cubicOriginHeight_relative_seam_ratios (L : LambdaTriple) (j : Fin 3) (u : ℍ) :
    let z := SideDevelopment.sideFrame j • u
    cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • z).im =
      cubicOriginHeight L j/u.im ∧
    cubicOriginHeight L (j+2) / ((cubicOriginFrame (j+2))⁻¹ • z).im =
      cubicOriginHeight L (j+2)*((u.re-1)^2+u.im^2)/u.im := by
  intro z
  have he : z = cubicOriginFrame j • u := by
    rw [show z = SideDevelopment.sideFrame j • u from rfl,←cubicOriginFrame_eq_sideFrame]
  have hBack₀ (u : ℍ) : (cubicOriginFrame (0:Fin 3))⁻¹ • u = planeTriangleCycle u := by
    apply MulAction.injective (cubicOriginFrame (0:Fin 3))
    change cubicOriginFrame 0 • ((cubicOriginFrame 0)⁻¹ • u) =
      cubicOriginFrame 0 • planeTriangleCycle u
    rw [smul_inv_smul,cubicOriginFrame_zero_smul,planeTriangleCycle_thrice]
  have hBack₁ (u : ℍ) : (cubicOriginFrame (1:Fin 3))⁻¹ • u =
      planeTriangleCycle (planeTriangleCycle u) := by
    apply MulAction.injective (cubicOriginFrame (1:Fin 3))
    change cubicOriginFrame 1 • ((cubicOriginFrame 1)⁻¹ • u) =
      cubicOriginFrame 1 • planeTriangleCycle (planeTriangleCycle u)
    rw [smul_inv_smul,cubicOriginFrame_one_smul,planeTriangleCycle_thrice]
  have hZ : (cubicOriginFrame (j+2))⁻¹ • z = planeTriangleCycle (planeTriangleCycle u) := by
    rw [he]
    fin_cases j
    · change ((1:PSL2)⁻¹) • (cubicOriginFrame 0 • u) = _
      rw [inv_one,one_smul,cubicOriginFrame_zero_smul]
    · change (cubicOriginFrame 0)⁻¹ • (cubicOriginFrame 1 • u) = _
      rw [hBack₀,cubicOriginFrame_one_smul]
    · change (cubicOriginFrame 1)⁻¹ • ((1:PSL2) • u) = _
      rw [one_smul,hBack₁]
  let U := planeTriangleCycle (planeTriangleCycle u)
  have hY := right_cubic_horocycle U
  change ((planeTriangleCycle U).re-1)^2+(planeTriangleCycle U).im^2 =
    U.im⁻¹*(planeTriangleCycle U).im at hY
  change ((planeTriangleCycle (planeTriangleCycle (planeTriangleCycle u))).re-1)^2+
    (planeTriangleCycle (planeTriangleCycle (planeTriangleCycle u))).im^2 =
    U.im⁻¹*(planeTriangleCycle (planeTriangleCycle (planeTriangleCycle u))).im at hY
  rw [planeTriangleCycle_thrice] at hY
  constructor
  · rw [he,inv_smul_smul]
  · rw [hZ,hY]
    field_simp [u.im_pos.ne',(planeTriangleCycle (planeTriangleCycle u)).im_pos.ne']
    rfl

private theorem cubicOriginFrame_end_side (j : Fin 3) (s : ℝ) :
    cubicOriginFrame (j+1) • sidePoint 1 s = sidePoint j s := by
  fin_cases j
  · change cubicOriginFrame 1 • sidePoint 1 s = sidePoint 0 s
    rw [cubicOriginFrame_one_smul,planeTriangleCycle_side_one]
  · exact one_smul PSL2 _
  · change cubicOriginFrame 0 • sidePoint 1 s = sidePoint 2 s
    rw [cubicOriginFrame_zero_smul,planeTriangleCycle_side_one,planeTriangleCycle_side_zero]

private theorem cubicOriginHeight_positive (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) : 0 < cubicOriginHeight L j := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity

theorem cubicOriginHeight_side_prod (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) : cubicOriginHeight L j * cubicOriginHeight L (j+1) = (L j / Real.sqrt 2)^2 := by
  have h0 := (hL 0).ne'
  have h1 := (hL 1).ne'
  have h2 := (hL 2).ne'
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases j
  · change (Real.sqrt 2 * L 1 / (L 0 * L 2))⁻¹ *
      (Real.sqrt 2 * L 2 / (L 0 * L 1))⁻¹ = (L 0 / Real.sqrt 2)^2
    field_simp
  · change (Real.sqrt 2 * L 2 / (L 0 * L 1))⁻¹ *
      (L 1 * L 2 / (Real.sqrt 2 * L 0)) = (L 1 / Real.sqrt 2)^2
    field_simp
  · change (L 1 * L 2 / (Real.sqrt 2 * L 0)) *
      (Real.sqrt 2 * L 1 / (L 0 * L 2))⁻¹ = (L 2 / Real.sqrt 2)^2
    field_simp

private theorem cubicOriginHeight_sideCentre (L : LambdaTriple) (j : Fin 3) :
    2 * sideCentre L j = Real.log (cubicOriginHeight L (j+1)) -
      Real.log (cubicOriginHeight L j) := by
  let d := horocycleData L
  fin_cases j
  · change 2*((Real.log d.1-Real.log d.2.1)/2) = Real.log d.2.1⁻¹-Real.log d.1⁻¹
    simp only [Real.log_inv]
    ring
  · change 2*((Real.log d.2.1+Real.log d.2.2)/2) = Real.log d.2.2-Real.log d.2.1⁻¹
    simp only [Real.log_inv]
    ring
  · change 2*((-Real.log d.2.2-Real.log d.1)/2) = Real.log d.1⁻¹-Real.log d.2.2
    simp only [Real.log_inv]
    ring

private theorem cubicOriginHeight_recenter (L : LambdaTriple) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    let c := sideCentre L j
    cubicOriginHeight L j * Real.exp c = L j / Real.sqrt 2 ∧
      cubicOriginHeight L (j+1) * Real.exp (-c) = L j / Real.sqrt 2 := by
  intro c
  let a := cubicOriginHeight L j
  let b := cubicOriginHeight L (j+1)
  let r := L j / Real.sqrt 2
  have ha : 0 < a := cubicOriginHeight_positive L hL j
  have hb : 0 < b := cubicOriginHeight_positive L hL (j+1)
  have hr : 0 < r := div_pos (hL j) (Real.sqrt_pos.mpr (by norm_num))
  have hProd : a*b = r^2 := cubicOriginHeight_side_prod L hL j
  have hc : 2*c = Real.log b-Real.log a := cubicOriginHeight_sideCentre L j
  have hExp : Real.exp c ^ 2 = b/a := by
    rw [pow_two,←Real.exp_add,←two_mul,hc,←Real.log_div hb.ne' ha.ne',Real.exp_log (div_pos hb ha)]
  have hStart : a * Real.exp c = r := by
    have hSq : (a*Real.exp c)^2 = r^2 := by
      rw [mul_pow,hExp,←hProd]
      field_simp
    exact (sq_eq_sq₀ (by positivity) hr.le).mp hSq
  have hPair : (a*Real.exp c)*(b*Real.exp (-c)) = r*r := by
    calc
      _ = (a*b)*(Real.exp c * Real.exp (-c)) := by ring
      _ = _ := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,hProd,pow_two]
  rw [hStart] at hPair
  exact ⟨hStart,mul_left_cancel₀ hr.ne' hPair⟩

/-- Exact ratios of the two physical endpoint levels along an oriented
side. The two levels exchange at its decorated center. -/
theorem cubicOriginHeight_side_levels (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) (s : ℝ) :
    let c := sideCentre L j
    cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • sidePoint j s).im =
      (L j / Real.sqrt 2) * Real.exp (s-c) ∧
    cubicOriginHeight L (j+1) / ((cubicOriginFrame (j+1))⁻¹ • sidePoint j s).im =
      (L j / Real.sqrt 2) * Real.exp (c-s) := by
  intro c
  obtain ⟨hA,hB⟩ := cubicOriginHeight_recenter L hL j
  change cubicOriginHeight L j * Real.exp c = _ at hA
  change cubicOriginHeight L (j+1) * Real.exp (-c) = _ at hB
  have h₁ : (cubicOriginFrame j)⁻¹ • sidePoint j s = sidePoint 2 s := by
    rw [←cubicOriginFrame_start_side j s,inv_smul_smul]
  have h₂ : (cubicOriginFrame (j+1))⁻¹ • sidePoint j s = sidePoint 1 s := by
    rw [←cubicOriginFrame_end_side j s,inv_smul_smul]
  rw [h₁,h₂]
  change cubicOriginHeight L j / Real.exp (-s) = _ ∧ cubicOriginHeight L (j+1) / Real.exp s = _
  constructor
  · rw [←hA,mul_assoc,←Real.exp_add,add_sub_cancel,Real.exp_neg,div_inv_eq_mul]
  · rw [←hB,mul_assoc,←Real.exp_add,show -c+(c-s) = -s by ring,Real.exp_neg,div_eq_mul_inv]

private theorem adjacent_origin_parent_cubic_of_side_ne_zero {c : Code}
    {v w : Vertex c} {j k : Fin 3} (hSide : AdjacentSides c v j w k)
    (hV : vertexAngles c v = none) : j = 0 := by
  rcases hSide.2 with ⟨p,hp,h | h⟩
  · exact h.2.2
  · obtain ⟨q,b,rfl,hv,_⟩ := h
    have hChild : ValidAddress c (q++[b]) := by simpa only [hp] using w.property
    change (trace c (q++[b])).isSome at hChild
    rw [trace_append_step] at hChild
    cases hT : trace c q with
    | none => simp [hT] at hChild
    | some z =>
      cases hN : nextState c b z.1 with
      | none => simp [hT,hN] at hChild
      | some r =>
        obtain ⟨ab,hAngle,_⟩ := nextState_increment c b z.1 r hN
        simp [vertexAngles,hv,hT,hAngle] at hV

private theorem actual_origin_sideCentre_eq (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) (j : Fin 3) (hSide : vertexAngles (.inl t.val) v = none → j = 0) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    sideCentre (fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k) j =
      vertexCentre (.inl t.val) v j := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  have hScale := OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hLambda := WP.V5.Brownian.BC.VertexRoot.vertexLambdas_positive (.inl t.val) t.property v
  rw [show (fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k) =
    VertexRoot.scaleTriple (finiteOriginScale t.val) (vertexLambdas (.inl t.val) v) from rfl,
    VertexRoot.sideCentre_scale _ _ hScale hLambda]
  cases hV : vertexAngles (.inl t.val) v with
  | some ab => simp only [vertexCentre,hV]
  | none =>
    obtain rfl := hSide hV
    simp [vertexCentre,sideCentre,horocycleData,vertexLambdas,hV]

/-- The two actual endpoint levels on every glued tree edge are exchanged
across the reversed seam. This includes a seam of the root or a folded leaf:
only the two decorated ideal endpoints on side 0 enter the calculation. -/
theorem actual_adjacent_origin_endpoint_levels
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (s : ℝ) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let A (u : Vertex (.inl t.val)) (i : Fin 3) (z : ℍ) :=
      cubicOriginHeight (fun b => finiteOriginScale t.val * vertexLambdas (.inl t.val) u b) i /
        ((R.geometry.atlas.chart u * cubicOriginFrame i)⁻¹ • z).im
    let z := R.geometry.atlas.chart v • sidePoint j s
    A v j z = A w (k+1) z ∧ A v (j+1) z = A w k z := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro A z
  let L (u : Vertex (.inl t.val)) : LambdaTriple :=
    fun b => finiteOriginScale t.val * vertexLambdas (.inl t.val) u b
  let s' := vertexCentre (.inl t.val) v j+vertexCentre (.inl t.val) w k-s
  have hVert : z = R.geometry.atlas.chart v • sidePoint j s := rfl
  have hOther : z = R.geometry.atlas.chart w • sidePoint k s' :=
    hVert.trans (R.geometry.atlas.edge_match v w j k s hSide)
  have hPositive (u : Vertex (.inl t.val)) (b : Fin 3) : 0 < L u b :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (VertexRoot.vertexLambdas_positive (.inl t.val) t.property u b)
  have hPairA := cubicOriginHeight_side_levels (L v) (hPositive v) j s
  have hPairB := cubicOriginHeight_side_levels (L w) (hPositive w) k s'
  dsimp only at hPairA hPairB
  rw [actual_origin_sideCentre_eq t R v j (adjacent_origin_parent_cubic_of_side_ne_zero hSide)] at hPairA
  rw [actual_origin_sideCentre_eq t R w k (fun _ => hSide.1)] at hPairB
  have hValue (u : Vertex (.inl t.val)) (i : Fin 3) (p : ℍ)
      (hZ : z = R.geometry.atlas.chart u • p) :
      A u i z = cubicOriginHeight (L u) i / ((cubicOriginFrame i)⁻¹ • p).im := by
    dsimp only [A,L]
    rw [hZ,mul_inv_rev,mul_smul,inv_smul_smul]
  have hLambda : L v j = L w k := congrArg (fun l => finiteOriginScale t.val*l)
    (actual_AdjacentSides_lambda (.inl t.val) t.property v j w k hSide)
  constructor
  · rw [hValue v j _ hVert, hValue w (k+1) _ hOther,hPairA.1,hPairB.2,hLambda]
    congr 2
    dsimp only [s']
    ring
  · rw [hValue v (j+1) _ hVert, hValue w k _ hOther,hPairA.2,hPairB.1,hLambda]
    congr 2
    dsimp only [s']
    ring

private theorem cubicOriginMatrix_height (A : SL(2,ℝ)) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom G z) = _
  rw [A.property,abs_one,one_mul]
  congr 1
  change Complex.normSq ((A 1 0:ℂ)*(z:ℂ)+(A 1 1:ℂ)) = _
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]

private theorem cubicOriginMatrix_height_scale_const_abscissa (A : SL(2,ℝ))
    (H : ℝ) (hH : 0 < H) (hHeight : ∀ z : ℍ, (A • z).im = z.im/H)
    (z w : ℍ) (hz : z.re = w.re) : (A • z).re = (A • w).re := by
  have hDen (z : ℍ) : (A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2 = H := by
    have he := hHeight z
    rw [cubicOriginMatrix_height] at he
    have hNz : (A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2 ≠ 0 := by
      intro h
      rw [h,div_zero] at he
      exact (div_pos z.im_pos hH).ne' he.symm
    exact (mul_left_cancel₀ z.im_pos.ne' ((div_eq_div_iff hNz hH.ne').mp he)).symm
  let u : ℍ := ⟨⟨0,1⟩,by norm_num⟩
  let v : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  have hu := hDen u
  have hv := hDen v
  change (A 1 0*0+A 1 1)^2+(A 1 0*1)^2 = H at hu
  change (A 1 0*0+A 1 1)^2+(A 1 0*2)^2 = H at hv
  simp only [mul_zero,zero_add,mul_one] at hu hv
  have hc : A 1 0 = 0 := by
    by_contra h
    have hPos : 0 < (A 1 0)^2 := by
      rw [←sq_abs]
      exact sq_pos_of_pos (abs_pos.mpr h)
    nlinarith only [hu,hv,hPos]
  have hd : A 1 1 ≠ 0 := by
    intro h
    simp [hc,h] at hu
    exact hH.ne' hu.symm
  have hre (q : ℍ) : (A • q).re = (A 0 0*q.re+A 0 1)/(A 1 1) := by
    change ((A • q:ℍ):ℂ).re = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (((A 0 0:ℂ)*(q:ℂ)+(A 0 1:ℂ)) /
      ((A 1 0:ℂ)*(q:ℂ)+(A 1 1:ℂ))).re = _
    simp only [hc,Complex.ofReal_zero,zero_mul,zero_add,Complex.div_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,Complex.normSq_ofReal,UpperHalfPlane.coe_re]
    field_simp [hd]
    ring
  rw [hre,hre,hz]

private theorem cubicOriginMatrix_radius_on_axis (M : SL(2,ℝ)) (x r : ℝ) (hr : 0 < r)
    (hD : ∀ y : ℝ, 0 < y → (M 1 0*x+M 1 1)^2+(M 1 0*y)^2 = r^2*y^2) :
    |M 1 0| = r ∧ M 1 0*x+M 1 1 = 0 := by
  have h₁ := hD 1 (by norm_num)
  have h₂ := hD 2 (by norm_num)
  norm_num at h₁ h₂
  have hc : (M 1 0)^2 = r^2 := by nlinarith only [h₁,h₂]
  have hx : (M 1 0*x+M 1 1)^2 = 0 := by linarith only [h₁,hc]
  refine ⟨(sq_eq_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using hc),?_⟩
  rw [pow_two] at hx
  exact (mul_eq_zero.mp hx).elim id id

/-- In the width-one frame of one of the two actual origin horocycles
at a cubic side, their physical comparison circle has radius `sqrt 2 / L`.
The center is the actual axis's abscissa. The theorem constructs the two
literal original deck translates supplying the comparison. -/
theorem actual_cubic_origin_side_comparison_radius
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v : Vertex (.inl t.val))
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (j : Fin 3) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let S := R.cusps.atlas.scaling (R.cusps.labels i)
    let P : PSL2 := QuotientGroup.mk S
    let r := finiteOriginScale t.val * vertexLambdas (.inl t.val) v j / Real.sqrt 2
    ∃ (a b : Deck Γ) (m : R.cusps.lift.group) (x : ℝ),
      let M := inFrame S (m:SL(2,ℝ))
      (QuotientGroup.mk M : PSL2) = P⁻¹*(b:PSL2)⁻¹*(a:PSL2)*P ∧
      |M 1 0| = r ∧ M 1 0*x+M 1 1 = 0 ∧
        ∀ s : ℝ, let z := R.geometry.atlas.chart v • sidePoint j s
          let c := vertexCentre (.inl t.val) v j
          ((P⁻¹*(a:PSL2)⁻¹) • z).re = x ∧
            1/((P⁻¹*(a:PSL2)⁻¹) • z).im = r*Real.exp (s-c) ∧
            1/((P⁻¹*(b:PSL2)⁻¹) • z).im = r*Real.exp (c-s) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i S P r
  let L : LambdaTriple := fun k => finiteOriginScale t.val*vertexLambdas (.inl t.val) v k
  let c := sideCentre L j
  let z (s : ℝ) := R.geometry.atlas.chart v • sidePoint j s
  let B := R.geometry.atlas.chart v*cubicOriginFrame j
  let C := R.geometry.atlas.chart v*cubicOriginFrame (j+1)
  have hL (k : Fin 3) : 0 < L k := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
    (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hr : 0 < r := div_pos (hL j) (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨a,hA⟩ := actual_cubic_origin_levels_in_deck_orbit t R v ab hV j
  obtain ⟨b,hB⟩ := actual_cubic_origin_levels_in_deck_orbit t R v ab hV (j+1)
  let F : PSL2 := P⁻¹*(a:PSL2)⁻¹
  let G : PSL2 := P⁻¹*(b:PSL2)⁻¹
  let w (s : ℝ) := F • z s
  obtain ⟨A,hASL⟩ := QuotientGroup.mk_surjective (F*B)
  have hFrame (u : ℍ) : (A • u).im = u.im / cubicOriginHeight L j := by
    have h := hA (B • u)
    change cubicOriginHeight L j / (B⁻¹ • (B • u)).im = 1/(F • (B • u)).im at h
    rw [inv_smul_smul,←mul_smul,←hASL,mk_smul] at h
    have hH := cubicOriginHeight_positive L hL j
    exact (eq_div_iff hH.ne').mpr (by
      rw [div_eq_div_iff u.im_pos.ne' (A • u).im_pos.ne',one_mul,mul_comm] at h
      exact h)
  have hOn (s : ℝ) : w s = A • sidePoint 2 s := by
    change F • (R.geometry.atlas.chart v • sidePoint j s) = _
    rw [←cubicOriginFrame_start_side j s,←mul_smul,←mul_smul,mul_assoc,
      show R.geometry.atlas.chart v*cubicOriginFrame j = B from rfl,←hASL,mk_smul]
  let x := (w 0).re
  have hSame (s : ℝ) : (w s).re = x := by
    change (w s).re = (w 0).re
    rw [hOn,hOn]
    exact cubicOriginMatrix_height_scale_const_abscissa A (cubicOriginHeight L j)
      (cubicOriginHeight_positive L hL j) hFrame _ _ rfl
  have hFirst (s : ℝ) : 1/(w s).im = r * Real.exp (s-c) := by
    have h := hA (z s)
    change cubicOriginHeight L j / (B⁻¹ • z s).im = 1/(w s).im at h
    rw [←h]
    dsimp only [B,z]
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
    exact (cubicOriginHeight_side_levels L hL j s).1
  have hOther (s : ℝ) : 1/(G • z s).im = r * Real.exp (c-s) := by
    have h := hB (z s)
    change cubicOriginHeight L (j+1) / (C⁻¹ • z s).im = 1/(G • z s).im at h
    rw [←h]
    dsimp only [C,z]
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
    exact (cubicOriginHeight_side_levels L hL j s).2
  let m := R.cusps.lift.equivalence.symm (b⁻¹*a)
  let M := inFrame S (m:SL(2,ℝ))
  have hMSL : (QuotientGroup.mk M:PSL2) = G*F⁻¹ := by
    dsimp only [M,inFrame]
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,R.cusps.lift.projects m]
    change P⁻¹ * ((R.cusps.lift.equivalence m:Deck Γ):PSL2) * P = _
    rw [show R.cusps.lift.equivalence m = b⁻¹*a from R.cusps.lift.equivalence.apply_symm_apply _,
      Subgroup.coe_mul,Subgroup.coe_inv]
    dsimp only [G,F]
    group
  have hAct (s : ℝ) : M • w s = G • z s := by
    rw [←show (QuotientGroup.mk M:PSL2) • w s = M • w s from mk_smul _ _,hMSL,mul_smul]
    change G • (F⁻¹ • (F • z s)) = _
    rw [inv_smul_smul]
  have hFactor (s : ℝ) : (M 1 0*x+M 1 1)^2+(M 1 0*(w s).im)^2 = r^2*(w s).im^2 := by
    have hProd : (1/(w s).im)*(1/(M • w s).im) = r^2 := by
      rw [hFirst,hAct,hOther]
      rw [show (r*Real.exp (s-c))*(r*Real.exp (c-s)) =
        r^2*(Real.exp (s-c)*Real.exp (c-s)) by ring,←Real.exp_add,
        show s-c+(c-s) = 0 by ring,Real.exp_zero,mul_one]
    rw [cubicOriginMatrix_height,hSame,one_div,one_div,inv_div] at hProd
    field_simp [(w s).im_pos.ne'] at hProd
    linear_combination hProd
  have hSurj (y : ℝ) (hy : 0 < y) : ∃ s, (w s).im = y := by
    let s := c-Real.log (r*y)
    have he := hFirst s
    have hs : s-c = -Real.log (r*y) := by dsimp [s]; ring
    rw [hs,Real.exp_neg,Real.exp_log (mul_pos hr hy)] at he
    have hVal : r*(r*y)⁻¹ = 1/y := by field_simp [hr.ne',hy.ne']
    rw [hVal] at he
    exact ⟨s,inv_injective (by simpa only [one_div] using he)⟩
  have hAxis (y : ℝ) (hy : 0 < y) : (M 1 0*x+M 1 1)^2+(M 1 0*y)^2 = r^2*y^2 := by
    obtain ⟨s,hs⟩ := hSurj y hy
    simpa only [hs] using hFactor s
  obtain ⟨hRadius,hCenter⟩ := cubicOriginMatrix_radius_on_axis M x r hr hAxis
  have hC : c = vertexCentre (.inl t.val) v j :=
    actual_origin_sideCentre_eq t R v j (by rw [hV]; simp)
  refine ⟨a,b,m,x,?_,hRadius,hCenter,fun s => ⟨hSame s,?_,?_⟩⟩
  · rw [hMSL]
    dsimp only [G,F]
    group
  · change 1/(w s).im = r*Real.exp (s-vertexCentre (.inl t.val) v j)
    rw [←hC]
    exact hFirst s
  · change 1/(G • z s).im = r*Real.exp (vertexCentre (.inl t.val) v j-s)
    rw [←hC]
    exact hOther s

end WP.V5.Brownian.BC
