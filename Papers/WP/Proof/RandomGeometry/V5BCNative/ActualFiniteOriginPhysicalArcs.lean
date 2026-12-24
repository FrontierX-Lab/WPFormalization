import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginSubtreeMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginFrameTransport

/-! At the common physical height of the finite origin decoration, each
original corner contributes exactly its closed horizontal interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.Geometry.HyperbolicModel.Axial

def finiteOriginHorizontal (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ := ⟨⟨x,y⟩,hy⟩

private theorem origin_corner_rotates_triangle (j : Fin 3) (z : ℍ) :
    cubicOriginFrame j • z ∈ triangleRegion ↔ z ∈ triangleRegion := by
  fin_cases j
  · change cubicOriginFrame 0 • z ∈ triangleRegion ↔ z ∈ triangleRegion
    rw [show cubicOriginFrame 0 = (QuotientGroup.mk triangleCycleMatrix : PSL2)^2 by
      simp [cubicOriginFrame],pow_two,mul_smul,mk_smul,mk_smul]
    change planeTriangleCycle (planeTriangleCycle z) ∈ triangleRegion ↔ z ∈ triangleRegion
    constructor
    · intro h
      simpa only [planeTriangleCycle_thrice] using planeTriangleCycle_mem _ h
    · intro h
      exact planeTriangleCycle_mem _ (planeTriangleCycle_mem _ h)
  · change cubicOriginFrame 1 • z ∈ triangleRegion ↔ z ∈ triangleRegion
    rw [show cubicOriginFrame 1 = (QuotientGroup.mk triangleCycleMatrix : PSL2) by
      simp [cubicOriginFrame],mk_smul]
    change planeTriangleCycle z ∈ triangleRegion ↔ z ∈ triangleRegion
    constructor
    · intro h
      simpa only [planeTriangleCycle_thrice] using
        planeTriangleCycle_mem _ (planeTriangleCycle_mem _ h)
    · exact planeTriangleCycle_mem _
  · change (1 : PSL2) • z ∈ triangleRegion ↔ _
    rw [one_smul]

private theorem origin_raw_corner_frame_slice (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) (y : ℝ) (hy : 0 < y) (hY : rawOriginCornerWidth L j ≤ y) :
    (fun x => rawOriginCornerFrame L j • finiteOriginHorizontal y hy x) ''
        Icc 0 (rawOriginCornerWidth L j) =
      {z ∈ triangleRegion | ((rawOriginCornerFrame L j)⁻¹ • z).im = y} := by
  let h := cubicOriginHeight L j
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hh : 0 < h := by
    dsimp only [h]
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hheight : 1 ≤ h * y := by
    change h⁻¹ ≤ y at hY
    simpa [hh.ne',mul_comm h y] using mul_le_mul_of_nonneg_left hY hh.le
  have hM (x : ℝ) : rawOriginCornerFrame L j • finiteOriginHorizontal y hy x ∈ triangleRegion ↔
      x ∈ Icc 0 (rawOriginCornerWidth L j) := by
    change (cubicOriginFrame j *
      (QuotientGroup.mk (diagonal (Real.log h)) : PSL2)) •
        finiteOriginHorizontal y hy x ∈ _ ↔ _
    rw [mul_smul,origin_corner_rotates_triangle,mk_smul,diagonal_smul,triangleRegion_iff]
    simp only [UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im,Complex.normSq_apply,
      UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    change (0 ≤ Real.exp (Real.log h) * x ∧ Real.exp (Real.log h) * x ≤ 1 ∧
      Real.exp (Real.log h) * x ≤
        Real.exp (Real.log h) * x * (Real.exp (Real.log h) * x) +
        Real.exp (Real.log h) * y * (Real.exp (Real.log h) * y)) ↔
      0 ≤ x ∧ x ≤ h⁻¹
    rw [Real.exp_log hh,←one_div]
    constructor
    · rintro ⟨hx₀,hx₁,_⟩
      exact ⟨(mul_nonneg_iff_of_pos_left hh).mp hx₀,
        (le_div_iff₀ hh).mpr (by simpa only [mul_comm] using hx₁)⟩
    · rintro ⟨hx₀,hx₁⟩
      have hX₁ : h*x ≤ 1 := by
        simpa only [mul_comm] using (le_div_iff₀ hh).mp hx₁
      have hYsq : 1 ≤ (h*y) * (h*y) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hheight) (by positivity : 0 ≤ h*y+1)]
      exact ⟨mul_nonneg hh.le hx₀,hX₁,by nlinarith only [hX₁,hYsq,sq_nonneg (h*x)]⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(hM x).mpr hx,by rw [inv_smul_smul]; rfl⟩
  · rintro ⟨hz,hzy⟩
    let w := (rawOriginCornerFrame L j)⁻¹ • z
    have hw : finiteOriginHorizontal y hy w.re = w :=
      UpperHalfPlane.ext_re_im rfl hzy.symm
    have he : rawOriginCornerFrame L j • finiteOriginHorizontal y hy w.re = z := by
      rw [hw]
      exact smul_inv_smul _ _
    exact ⟨w.re,(hM w.re).mp (he.symm ▸ hz),he⟩

def finiteOriginObservedPoint {t : FiniteTree} (D : DevelopingRealization (.inl t))
    (A : PSL2) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    OrbitSurface (actualGroup D.atlas D.holonomy) :=
  projection _ (A • finiteOriginHorizontal y hy x)

def finiteOriginObservedCorner {t : FiniteTree} (D : DevelopingRealization (.inl t))
    (v : Vertex (.inl t)) (j : Fin 3) (y : ℝ) (hy : 0 < y) :
    Set (OrbitSurface (actualGroup D.atlas D.holonomy)) :=
  finiteOriginObservedPoint D (finiteRawOriginCornerFrame D.atlas v j) y hy ''
    Icc 0 (finiteRawOriginCornerWidth v j)

def finiteOriginObservedPiece {t : FiniteTree} (D : DevelopingRealization (.inl t))
    (v : Vertex (.inl t)) (y : ℝ) (hy : 0 < y) :
    Set (OrbitSurface (actualGroup D.atlas D.holonomy)) :=
  finiteOriginObservedCorner D v 0 y hy ∪ finiteOriginObservedCorner D v 1 y hy ∪
    {z | ¬IsLeaf (.inl t) v ∧ z ∈ finiteOriginObservedCorner D v 2 y hy}

private theorem physical_origin_piece_level (t : StrictFiniteTree 0) (v : Vertex (.inl t.val))
    (y : ℝ) (hy : 0 < y) (z : Triangle) :
    z ∈ pieceOriginHorocycle (.inl t.val) v y ↔
      ((rawOriginCornerFrame (vertexLambdas (.inl t.val) v) 0)⁻¹ • z.val).im = y ∨
      ((rawOriginCornerFrame (vertexLambdas (.inl t.val) v) 1)⁻¹ • z.val).im = y ∨
      (¬IsLeaf (.inl t.val) v ∧
        ((rawOriginCornerFrame (vertexLambdas (.inl t.val) v) 2)⁻¹ • z.val).im = y) := by
  let L := vertexLambdas (.inl t.val) v
  have hL := vertexLambdas_positive (.inl t.val) t.property v
  let d := horocycleData L
  have hz := z.val.im_pos
  obtain ⟨h₀,h₁,h₂⟩ := cubicOriginHeight_model_ratios L hL z.val
  have hRaw (j : Fin 3) : ((rawOriginCornerFrame L j)⁻¹ • z.val).im = y ↔
      cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • z.val).im = y⁻¹ := by
    rw [(rawOriginCornerFrame_inv_coordinates L hL j z.val).2]
    rw [←inv_div]
    constructor
    · intro h
      rw [←h,inv_inv]
    · intro h
      rw [h,inv_inv]
  rw [hRaw 0,hRaw 1,hRaw 2,h₀,h₁,h₂]
  have hL₀ := hL 0
  have hL₁ := hL 1
  have hL₂ := hL 2
  have hd₀ : 0 < d.1 := by dsimp only [d,horocycleData]; positivity
  have hd₁ : 0 < d.2.1 := by dsimp only [d,horocycleData]; positivity
  have hd₂ : 0 < d.2.2 := by dsimp only [d,horocycleData]; positivity
  have e₀ : (z.val.re^2+z.val.im^2)/(d.1*z.val.im) = y⁻¹ ↔
      z.val.re^2+z.val.im^2 = (d.1/y)*z.val.im := by
    rw [div_eq_iff (mul_pos hd₀ hz).ne']
    rw [show y⁻¹ * (d.1 * z.val.im) = (d.1/y)*z.val.im by ring]
  have e₁ : ((z.val.re-1)^2+z.val.im^2)/(d.2.1*z.val.im) = y⁻¹ ↔
      (z.val.re-1)^2+z.val.im^2 = (d.2.1/y)*z.val.im := by
    rw [div_eq_iff (mul_pos hd₁ hz).ne']
    rw [show y⁻¹ * (d.2.1 * z.val.im) = (d.2.1/y)*z.val.im by ring]
  have e₂ : d.2.2/z.val.im = y⁻¹ ↔ z.val.im = y*d.2.2 := by
    rw [div_eq_iff hz.ne']
    constructor
    · intro h
      rw [h,←mul_assoc,mul_inv_cancel₀ hy.ne',one_mul]
    · intro h
      rw [h,←mul_assoc,inv_mul_cancel₀ hy.ne',one_mul]
  change _ ↔ (_ / (d.1 * z.val.im) = y⁻¹ ∨ _ / (d.2.1 * z.val.im) = y⁻¹ ∨
    (¬IsLeaf (.inl t.val) v ∧ d.2.2 / z.val.im = y⁻¹))
  rw [e₀,e₁,e₂]
  cases hV : vertexAngles (.inl t.val) v with
  | none =>
    have hConst (j : Fin 3) : L j = L 0 := by simp [L,vertexLambdas,hV]
    have hd : d.1 = Real.sqrt 2 / L 0 ∧ d.2.1 = Real.sqrt 2 / L 0 := by
      change (Real.sqrt 2 * L 1 / (L 0 * L 2) = _) ∧
        (Real.sqrt 2 * L 2 / (L 0 * L 1) = _)
      rw [hConst 1,hConst 2]
      constructor <;> field_simp [hL₀.ne']
    unfold pieceOriginHorocycle
    simp only [hV,IsLeaf,reduceIte,Option.isSome_none,Bool.false_eq_true,false_and,
      or_false,not_true_eq_false,hd.1,hd.2]
    have hEq : Real.sqrt 2 / (y * L 0) = Real.sqrt 2 / L 0 / y := by ring
    simp only [mem_ofPred_eq,←show L 0 = vertexLambdas (.inl t.val) v 0 from rfl,hEq]
  | some ab =>
    unfold pieceOriginHorocycle
    simp only [hV,IsLeaf,Option.isSome_some,Option.some_ne_none,not_false_eq_true,true_and]
    have hD := horocycleData_scale y L hy.ne'
    change z.val.re ^ 2 + z.val.im ^ 2 = (horocycleData (scaleTriple y L)).1 * z.val.im ∨
      (z.val.re-1)^2+z.val.im^2 = (horocycleData (scaleTriple y L)).2.1 * z.val.im ∨
      z.val.im = (horocycleData (scaleTriple y L)).2.2 ↔ _
    rw [hD]

theorem actual_finite_origin_piece_arc_readout (t : StrictFiniteTree 0)
    (D : DevelopingRealization (.inl t.val)) (v : Vertex (.inl t.val))
    (y : ℝ) (hy : 0 < y)
    (hWidth : ∀ j, j ≠ (2 : Fin 3) ∨ ¬IsLeaf (.inl t.val) v →
      finiteRawOriginCornerWidth v j ≤ y) :
    D.isometry '' (pieceMap (.inl t.val) D.regular.metric v ''
      pieceOriginHorocycle (.inl t.val) v y) = finiteOriginObservedPiece D v y hy := by
  let L := vertexLambdas (.inl t.val) v
  have hL := vertexLambdas_positive (.inl t.val) t.property v
  have hArc (j : Fin 3) (hj : j ≠ 2 ∨ ¬IsLeaf (.inl t.val) v) :
      finiteOriginObservedCorner D v j y hy =
        (fun z : ℍ => projection _ (D.atlas.chart v • z)) ''
          {z ∈ triangleRegion | ((rawOriginCornerFrame L j)⁻¹ • z).im = y} := by
    rw [←origin_raw_corner_frame_slice L hL j y hy (hWidth j hj),image_image]
    unfold finiteOriginObservedCorner finiteOriginObservedPoint finiteRawOriginCornerFrame
    congr 1
    funext x
    rw [mul_smul]
  rw [image_image]
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    change D.isometry (pieceMap (.inl t.val) D.regular.metric v z) ∈ _
    rw [D.onPieces]
    obtain h | h | ⟨hV,h⟩ := (physical_origin_piece_level t v y hy z).mp hz
    · exact Or.inl (Or.inl (by rw [hArc 0 (Or.inl (by decide))]; exact ⟨z.val,⟨z.property,h⟩,rfl⟩))
    · exact Or.inl (Or.inr (by rw [hArc 1 (Or.inl (by decide))]; exact ⟨z.val,⟨z.property,h⟩,rfl⟩))
    · exact Or.inr ⟨hV,by rw [hArc 2 (Or.inr hV)]; exact ⟨z.val,⟨z.property,h⟩,rfl⟩⟩
  · have hBack (j : Fin 3) (hj : j ≠ 2 ∨ ¬IsLeaf (.inl t.val) v)
        (hq : q ∈ finiteOriginObservedCorner D v j y hy) :
        ∃ z : Triangle, ((rawOriginCornerFrame L j)⁻¹ • z.val).im = y ∧
          D.isometry (pieceMap (.inl t.val) D.regular.metric v z) = q := by
      rw [hArc j hj] at hq
      obtain ⟨z,⟨hz,he⟩,hq⟩ := hq
      exact ⟨⟨z,hz⟩,he,(D.onPieces v ⟨z,hz⟩).trans hq⟩
    rintro ((h | h) | ⟨hV,h⟩)
    · obtain ⟨z,hz,hq⟩ := hBack 0 (Or.inl (by decide)) h
      exact ⟨z,(physical_origin_piece_level t v y hy z).mpr (Or.inl hz),hq⟩
    · obtain ⟨z,hz,hq⟩ := hBack 1 (Or.inl (by decide)) h
      exact ⟨z,(physical_origin_piece_level t v y hy z).mpr (Or.inr (Or.inl hz)),hq⟩
    · obtain ⟨z,hz,hq⟩ := hBack 2 (Or.inr hV) h
      exact ⟨z,(physical_origin_piece_level t v y hy z).mpr (Or.inr (Or.inr ⟨hV,hz⟩)),hq⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
