import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicCorrespondence

/-! Ordered physical ideal corners fix the original local triangle
chart, and the exact cubic center recovers the two strict angles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

set_option maxHeartbeats 1600000 in
-- The three exact ideal corner stabilizers reduce to the scalar SL matrix.
/-- An SL map fixing the three ordered original ideal corners acts as
the identity on the upper half-plane. -/
theorem sl_action_eq_self_of_triangle_ideal_corners (T : SL(2, ℝ))
    (h : ∀ k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (triangleKleinCorner k) =
      triangleKleinCorner k) (z : ℍ) : T • z = z := by
  have hIC : Complex.I ∈ closedBall (0 : ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  have hCorner (j : Fin 3) : triangleKleinCorner j ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,triangleKleinCorner_norm]
  have hLower : T 1 0 = 0 := (kleinAction_I_iff_lower_zero T).mp (h 2)
  have hConj (j : Fin 3) : ((triangleCornerSL j)⁻¹ * T * triangleCornerSL j) 1 0 = 0 := by
    let C := triangleCornerSL j
    apply (kleinAction_I_iff_lower_zero ((C⁻¹ * T) * C)).mp
    rw [slKleinAction_mul_closed _ _ hIC,triangleCornerSL_klein_I,
      slKleinAction_mul_closed _ _ (hCorner j),h j,←triangleCornerSL_klein_I j,
      ←slKleinAction_mul_closed _ _ hIC,inv_mul_cancel,map_one]
    exact kleinAction_one_closed hIC
  have hEntry (C : SL(2, ℝ)) :
      (C⁻¹ * T * C) 1 0 =
        (-C 1 0 * T 0 0 + C 0 0 * T 1 0) * C 0 0 +
          (-C 1 0 * T 0 1 + C 0 0 * T 1 1) * C 1 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have hC₀ : triangleCornerSL 0 0 0 = 0 := by
    norm_num [triangleCornerSL,triangleCycleMatrix,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hC₁ : triangleCornerSL 0 1 0 = 1 := by
    norm_num [triangleCornerSL,triangleCycleMatrix,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hUpper : T 0 1 = 0 := by
    have h0 := hConj 0
    rw [hEntry,hC₀,hC₁] at h0
    linarith only [h0]
  have hDiag : T 0 0 = T 1 1 := by
    have h1 := hConj 1
    have h00 : triangleCornerSL 1 0 0 = 1 := by norm_num [triangleCornerSL,triangleCycleMatrix]
    have h10 : triangleCornerSL 1 1 0 = 1 := by norm_num [triangleCornerSL,triangleCycleMatrix]
    rw [hEntry,h00,h10,hLower,hUpper] at h1
    linarith only [h1]
  have hD : T 0 0 ≠ 0 := by
    intro hE
    have hDet := T.det_coe
    rw [Matrix.det_fin_two] at hDet
    change T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1 at hDet
    simp [hE,hLower] at hDet
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,hLower,hUpper,←hDiag]
  simp only [Algebra.algebraMap_self_apply,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  field_simp [Complex.ofReal_ne_zero.mpr hD]

private theorem strict_angle_ray_injective {a b r s : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hr : 0 < r) (hs : 0 < s)
    (hRe : r * Real.cos a = s * Real.cos b) (hIm : r * Real.sin a = s * Real.sin b) :
    a = b := by
  have hCross : (r * Real.cos a) * (s * Real.sin b) =
      (s * Real.cos b) * (r * Real.sin a) := by rw [hRe,hIm]
  have hMul : (r * s) * Real.sin (a - b) = 0 := by
    rw [Real.sin_sub]
    linear_combination -hCross
  have hSin := (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hr.ne' hs.ne')
  rcases lt_trichotomy a b with hab | hab | hab
  · have hp := Real.sin_pos_of_mem_Ioo (x := b - a) ⟨by linarith,by linarith⟩
    rw [show b - a = -(a - b) by ring,Real.sin_neg,hSin,neg_zero] at hp
    exact (lt_irrefl _ hp).elim
  · exact hab
  · have hp := Real.sin_pos_of_mem_Ioo (x := a - b) ⟨by linarith,by linarith⟩
    exact (hp.ne' hSin).elim

/-- The true triangle circumcenter formula determines its original
strict pair of Euclidean angles in the ordered local chart. -/
theorem original_cubic_angles_eq_of_local_center (u v : ℝ × ℝ)
    (hu : 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 < Real.pi)
    (hv : 0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 < Real.pi) (z : ℍ)
    (huR : z.re = (Real.sin u.1 / Real.sin (u.1 + u.2)) * Real.cos u.2)
    (huI : z.im = (Real.sin u.1 / Real.sin (u.1 + u.2)) * Real.sin u.2)
    (hvR : z.re = (Real.sin v.1 / Real.sin (v.1 + v.2)) * Real.cos v.2)
    (hvI : z.im = (Real.sin v.1 / Real.sin (v.1 + v.2)) * Real.sin v.2) : u = v := by
  have hu₀ : u.1 < Real.pi := by linarith only [hu.2.1,hu.2.2]
  have hu₁ : u.2 < Real.pi := by linarith only [hu.1,hu.2.2]
  have hv₀ : v.1 < Real.pi := by linarith only [hv.2.1,hv.2.2]
  have hv₁ : v.2 < Real.pi := by linarith only [hv.1,hv.2.2]
  have huDen := Real.sin_pos_of_mem_Ioo ⟨add_pos hu.1 hu.2.1,hu.2.2⟩
  have hvDen := Real.sin_pos_of_mem_Ioo ⟨add_pos hv.1 hv.2.1,hv.2.2⟩
  have hb : u.2 = v.2 :=
    strict_angle_ray_injective hu.2.1 hu₁ hv.2.1 hv₁
      (div_pos (Real.sin_pos_of_mem_Ioo ⟨hu.1,hu₀⟩) huDen)
      (div_pos (Real.sin_pos_of_mem_Ioo ⟨hv.1,hv₀⟩) hvDen)
      (huR.symm.trans hvR) (huI.symm.trans hvI)
  have hOther (w : ℝ × ℝ) (hDen : 0 < Real.sin (w.1 + w.2))
      (hwR : z.re = (Real.sin w.1 / Real.sin (w.1 + w.2)) * Real.cos w.2)
      (hwI : z.im = (Real.sin w.1 / Real.sin (w.1 + w.2)) * Real.sin w.2) :
      1 - z.re = (Real.sin w.2 / Real.sin (w.1 + w.2)) * Real.cos w.1 ∧
      z.im = (Real.sin w.2 / Real.sin (w.1 + w.2)) * Real.sin w.1 := by
    constructor
    · rw [hwR]
      field_simp [hDen.ne']
      rw [Real.sin_add]
      ring
    · rw [hwI]
      ring
  obtain ⟨huR',huI'⟩ := hOther u huDen huR huI
  obtain ⟨hvR',hvI'⟩ := hOther v hvDen hvR hvI
  have ha : u.1 = v.1 :=
    strict_angle_ray_injective hu.1 hu₀ hv.1 hv₀
      (div_pos (Real.sin_pos_of_mem_Ioo ⟨hu.2.1,hu₁⟩) huDen)
      (div_pos (Real.sin_pos_of_mem_Ioo ⟨hv.2.1,hv₁⟩) hvDen)
      (huR'.symm.trans hvR') (huI'.symm.trans hvI')
  exact Prod.ext ha hb

/-- Ordered transport of all three actual ideal corners transports
the entire original finite chart on the upper half-plane. -/
theorem actual_origin_ordered_chart_action_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (B : Vertex (.inl t.val) × R.cusps.lift.group)
    (C : Vertex (.inl s.val) × S.cusps.lift.group) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let M := (B.2 : SL(2, ℝ)) * finiteOriginKleinChart t R B.1
    let N := (C.2 : SL(2, ℝ)) * finiteOriginKleinChart s S C.1
    (∀ k, K (finiteOriginKleinTileCorner t R B k) = finiteOriginKleinTileCorner s S C k) →
    ∀ y : ℍ, A • (M • y) = N • y := by
  intro K M N hOrdered y
  let T := N⁻¹ * A * M
  have hFix (k : Fin 3) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (triangleKleinCorner k) =
        triangleKleinCorner k := by
    let z := triangleKleinCorner k
    have hz : z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall,dist_zero_right,show ‖z‖ = 1 from triangleKleinCorner_norm k]
    have hMz := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ M) hz
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (N⁻¹ * A * M)) z = z
    rw [slKleinAction_mul_closed _ _ hz,slKleinAction_mul_closed _ _ hMz]
    have hk := hOrdered k
    change K (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M) z) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N) z at hk
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N⁻¹)
      (K (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M) z)) = z
    rw [hk,←slKleinAction_mul_closed _ _ hz,inv_mul_cancel,map_one]
    exact kleinAction_one_closed hz
  have he := sl_action_eq_self_of_triangle_ideal_corners T hFix y
  apply MulAction.injective N⁻¹
  change N⁻¹ • (A • (M • y)) = N⁻¹ • (N • y)
  rw [inv_smul_smul]
  simpa only [T,mul_smul] using he

set_option maxHeartbeats 2000000 in
-- The literal cubic center and the original ordered chart transport together.
/-- Ordered transport of a genuine original cubic tile under a marked
origin isometry recovers its actual two strict stored angles. -/
theorem actual_origin_cubic_angles_eq_of_ordered_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (B : Vertex (.inl t.val) × R.cusps.lift.group)
    (C : Vertex (.inl s.val) × S.cusps.lift.group) (ab ab' : ℝ × ℝ)
    (hB : vertexAngles (.inl t.val) B.1 = some ab)
    (hC : vertexAngles (.inl s.val) C.1 = some ab') :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels i)
    let Q := S.cusps.atlas.scaling (S.cusps.labels j)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ →
    (∀ k, K (finiteOriginKleinTileCorner t R B k) = finiteOriginKleinTileCorner s S C k) →
    ab = ab' := by
  intro i j P Q K hPole hOrdered
  let G := finiteOriginKleinTileCorner t R B
  let H := finiteOriginKleinTileCorner s S C
  let M := (B.2 : SL(2, ℝ)) * finiteOriginKleinChart t R B.1
  let N := (C.2 : SL(2, ℝ)) * finiteOriginKleinChart s S C.1
  have hRange : range H = K '' range G := by
    ext q
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨G k,⟨k,rfl⟩,hOrdered k⟩
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨k,(hOrdered k).symm⟩
  obtain ⟨y,hyR,hyI,_,_⟩ := actual_finite_cubic_tile_plane_eq_support t R B.1 ab hB
    (finiteOriginKleinChart t R B.1) (finiteOriginKleinChart_mk t R B.1) B.2
  obtain ⟨C',⟨⟨ac,y',hC',hyR',hyI',hPos⟩,hCorners⟩,_⟩ :=
    actual_origin_cubic_atlas_index_transport t s R S hN hN' A e he B ab hB y hyR hyI hPole
  have hEq : C' = C := actual_origin_atlas_tile_index_eq_of_corner_set s S C' C
    (hCorners.trans hRange.symm)
  rw [hEq] at hC' hPos
  have hAngles : ac = ab' := Option.some.inj (hC'.symm.trans hC)
  subst ac
  change A • (M • y) = N • y' at hPos
  have hy : y = y' := MulAction.injective N
    ((actual_origin_ordered_chart_action_transport t s R S A B C hOrdered y).symm.trans hPos)
  rw [←hy] at hyR' hyI'
  exact original_cubic_angles_eq_of_local_center ab ab'
    (VertexRoot.vertexAngles_positive (.inl t.val) t.property B.1 ab hB)
    (VertexRoot.vertexAngles_positive (.inl s.val) s.property C.1 ab' hC)
    y hyR hyI hyR' hyI'

end WP.V5.Brownian.BC
