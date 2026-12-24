import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinThreeSiteClassification
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinBoundaryWeight

/-! The intrinsic origin site recovery respects an actual isometry
transporting the marked origin cusp of the original finite surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem upper_triangular_im_smul (B : SL(2, ℝ)) (hB : B 1 0 = 0) (z : ℍ) :
    (B • z).im = z.im / (B 1 1) ^ 2 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  change (G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |B.val.det| * z.im /
    Complex.normSq ((B 1 0 : ℂ) * (z : ℂ) + (B 1 1 : ℂ)) = _
  rw [B.property,abs_one,one_mul,hB]
  simp [Complex.normSq_ofReal,pow_two]

/-- Transporting the exact physical origin pole puts the relative
normalized origin cusp frame in upper triangular form. -/
theorem actual_origin_upper_frame_of_ideal_transport (C C' A : SL(2, ℝ))
    (h : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (originKleinPole C⁻¹) =
      originKleinPole C'⁻¹) :
    (C'⁻¹ * A * C) 1 0 = 0 := by
  let B := C'⁻¹ * A * C
  have hFrame : B⁻¹ = (C⁻¹ * A⁻¹) * (C'⁻¹)⁻¹ := by
    unfold B
    group
  have hPole : originKleinPole B⁻¹ = Complex.I := by
    rw [hFrame,originKleinPole_precompose,originKleinPole_precompose A C⁻¹,h,
      ←originKleinPole_precompose,mul_inv_cancel]
    norm_num [originKleinPole,Matrix.one_apply]
    rfl
  let T := B⁻¹
  have hNZ : (T 1 0)^2+(T 1 1)^2 ≠ 0 := by
    intro h
    have h₀ : T 1 0 = 0 := by nlinarith only [h,sq_nonneg (T 1 1)]
    have h₁ : T 1 1 = 0 := by nlinarith only [h,sq_nonneg (T 1 0)]
    have hDet := T.det_coe
    rw [Matrix.det_fin_two] at hDet
    change T 0 0*T 1 1-T 0 1*T 1 0 = 1 at hDet
    simp [h₀,h₁] at hDet
  have hEq := congrArg Complex.im hPole
  change ((T 1 1)^2-(T 1 0)^2)/((T 1 0)^2+(T 1 1)^2) = 1 at hEq
  have hT : T 1 0 = 0 := by
    rw [div_eq_iff hNZ,one_mul] at hEq
    nlinarith only [hEq,sq_nonneg (T 1 0)]
  change Matrix.adjugate B.val 1 0 = 0 at hT
  change B 1 0 = 0
  simpa [Matrix.adjugate_fin_two] using hT

set_option maxHeartbeats 1250000 in
-- The relative origin cusp frame and all translated site levels use the exact SL actions.
/-- The original nearest-site poles transform by the literal Klein
boundary action under an equivariant isometry sending origin to origin. -/
theorem actual_origin_nearest_site_poles_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (s.val.1.numLeaves+2) := ⟨s.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    ((C')⁻¹ * A * C) 1 0 = 0 →
    ∀ z : ℍ, actualOriginNearestSitePoles s S (A • z) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) '' actualOriginNearestSitePoles t R z := by
  intro i j C C' hUnchanged z
  let Δ := R.cusps.lift.group
  let Δ' := S.cusps.lift.group
  let B := C'⁻¹ * A * C
  let M (a : Δ) := C⁻¹ * ((a⁻¹ : Δ) : SL(2, ℝ))
  let N (b : Δ') := C'⁻¹ * ((b⁻¹ : Δ') : SL(2, ℝ))
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
  let α := ((B 1 1) ^ 2)⁻¹
  have hB : B 1 0 = 0 := hUnchanged
  have hD := B.det_coe
  rw [Matrix.det_fin_two] at hD
  change B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 at hD
  have hB1 : B 1 1 ≠ 0 := by
    intro h
    norm_num [hB,h] at hD
  have hα : 0 < α := inv_pos.mpr (sq_pos_of_ne_zero hB1)
  have hAct (a : Δ) (x : ℍ) : N (e a) • (A • x) = B • (M a • x) := by
    unfold N
    rw [mul_smul,←map_inv,he]
    change C'⁻¹ • (A • (((a⁻¹ : Δ) : SL(2, ℝ)) • x)) = _
    have hz : B * M a = C'⁻¹ * A * ((a⁻¹ : Δ) : SL(2, ℝ)) := by
      unfold B M
      group
    calc
      C'⁻¹ • (A • (((a⁻¹ : Δ) : SL(2, ℝ)) • x)) =
          (C'⁻¹ * A * ((a⁻¹ : Δ) : SL(2, ℝ))) • x := by simp only [mul_smul]
      _ = (B * M a) • x := by rw [hz]
      _ = B • (M a • x) := mul_smul _ _ _
  have hScaled (a : Δ) (x : ℍ) :
      α / (N (e a) • (A • x)).im = 1 / (M a • x).im := by
    rw [hAct,upper_triangular_im_smul B hB]
    change ((B 1 1)^2)⁻¹ / ((M a • x).im / (B 1 1)^2) = _
    field_simp [hB1,(M a • x).im_pos.ne']
  have hPole (a : Δ) : originKleinPole (N (e a)) = K (originKleinPole (M a)) := by
    have hP := (originKleinPole_eq_of_scaled_height (M a) (N (e a) * A) hα
      (fun x => by rw [mul_smul]; exact hScaled a x)).1
    have h := originKleinPole_precompose A (N (e a) * A)
    rw [mul_assoc,mul_inv_cancel,mul_one,←hP] at h
    exact h
  have hOrder (a b : Δ) :
      1 / (M a • z).im ≤ 1 / (M b • z).im ↔
        1 / (N (e a) • (A • z)).im ≤ 1 / (N (e b) • (A • z)).im := by
    rw [←hScaled a z,←hScaled b z]
    simp only [div_eq_mul_inv,one_mul]
    constructor
    · intro h
      exact le_of_not_gt fun hn => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn hα)
    · exact fun h => mul_le_mul_of_nonneg_left h hα.le
  ext u
  change (∃ a : Δ', originKleinPole (N a) = u ∧
      ∀ b : Δ', 1 / (N a • (A • z)).im ≤ 1 / (N b • (A • z)).im) ↔
    u ∈ K '' actualOriginNearestSitePoles t R z
  constructor
  · rintro ⟨b,hb,hBest⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨originKleinPole (M a),⟨a,rfl,fun b => (hOrder a b).mpr (hBest (e b))⟩,
      (hPole a).symm.trans hb⟩
  · rintro ⟨v,⟨a,ha,hBest⟩,hv⟩
    refine ⟨e a,by rw [hPole,ha,hv],?_⟩
    intro b
    obtain ⟨b',rfl⟩ := e.surjective b
    exact (hOrder a b').mp (hBest b')

private theorem origin_atlas_three_corners_injective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (D : Vertex (.inl t.val) × R.cusps.lift.group) :
    Function.Injective (finiteOriginKleinTileCorner t R D) := by
  intro i j he
  let B := (D.2 : SL(2, ℝ)) * finiteOriginKleinChart t R D.1
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i) =
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j) at he
  have hBall (k : Fin 3) : triangleKleinCorner k ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall.mpr (by rw [dist_zero_right,triangleKleinCorner_norm])
  have h := kleinAction_injOn_closedDisk _ (hBall i) (hBall j) he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso; norm_num [triangleKleinCorner,Complex.ext_iff] at h

set_option maxHeartbeats 1250000 in
-- The intrinsic point and all three ideal corners recover one original developed tile.
/-- A marked-origin isometry carries each actual cubic center to the
unique developed cubic of the target with the transported ideal corners. -/
theorem actual_origin_cubic_atlas_index_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (D : Vertex (.inl t.val) × R.cusps.lift.group) (ab : ℝ × ℝ)
    (hD : vertexAngles (.inl t.val) D.1 = some ab) (y : ℍ)
    (hyR : y.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2)
    (hyI : y.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (s.val.1.numLeaves+2) := ⟨s.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole C⁻¹) = originKleinPole C'⁻¹ →
    ∃! D' : Vertex (.inl s.val) × S.cusps.lift.group,
      (∃ (ab' : ℝ × ℝ) (y' : ℍ),
        vertexAngles (.inl s.val) D'.1 = some ab' ∧
        y'.re = (Real.sin ab'.1 / Real.sin (ab'.1 + ab'.2)) * Real.cos ab'.2 ∧
        y'.im = (Real.sin ab'.1 / Real.sin (ab'.1 + ab'.2)) * Real.sin ab'.2 ∧
        A • (((D.2 : SL(2, ℝ)) * finiteOriginKleinChart t R D.1) • y) =
          ((D'.2 : SL(2, ℝ)) * finiteOriginKleinChart s S D'.1) • y') ∧
      range (finiteOriginKleinTileCorner s S D') =
        K '' range (finiteOriginKleinTileCorner t R D) := by
  intro i j C C' K hPole
  have hUpper := actual_origin_upper_frame_of_ideal_transport C C' A hPole
  let Δ := S.cusps.lift.group
  let N (b : Δ) := C'⁻¹ * ((b⁻¹ : Δ) : SL(2, ℝ))
  let G := finiteOriginKleinTileCorner t R D
  let Z := ((D.2 : SL(2, ℝ)) * finiteOriginKleinChart t R D.1) • y
  have hNear : actualOriginNearestSitePoles s S (A • Z) = K '' range G := by
    rw [actual_origin_nearest_site_poles_transport t s R S A e he hUpper,
      actual_origin_cubic_center_recovers_corner_set t R hN D ab hD y hyR hyI]
  have hSite (k : Fin 3) : ∃ a : Δ, originKleinPole (N a) = K (G k) ∧
      ∀ b : Δ, 1 / (N a • (A • Z)).im ≤ 1 / (N b • (A • Z)).im := by
    change K (G k) ∈ actualOriginNearestSitePoles s S (A • Z)
    rw [hNear]
    exact ⟨G k,⟨k,rfl⟩,rfl⟩
  choose g hg hBest using hSite
  let h := 1 / (N (g 0) • (A • Z)).im
  have hInject : Function.Injective (fun k => originKleinPole (N (g k))) := by
    intro i j h
    change originKleinPole (N (g i)) = originKleinPole (N (g j)) at h
    rw [hg,hg] at h
    have hBall (k : Fin 3) : G k ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall.mpr (by rw [dist_zero_right,finiteOriginKleinTileCorner_norm])
    exact origin_atlas_three_corners_injective t R D
      (kleinAction_injOn_closedDisk _ (hBall i) (hBall j) h)
  have hEq (k : Fin 3) : 1 / (N (g k) • (A • Z)).im = h :=
    (hBest k (g 0)).antisymm (hBest 0 (g k))
  obtain ⟨D',ab',y',hD',hyR',hyI',hz⟩ :=
    (actual_origin_cubic_center_iff_three_nearest_sites s S hN' (A • Z)).mpr
      ⟨h,g,one_div_pos.mpr (N (g 0) • (A • Z)).im_pos,hInject,hBest 0,hEq⟩
  refine ⟨D',⟨⟨ab',y',hD',hyR',hyI',hz⟩,?_⟩,?_⟩
  · rw [←actual_origin_cubic_center_recovers_corner_set s S hN' D' ab' hD' y' hyR' hyI',
      ←hz,hNear]
  · rintro B ⟨⟨b,u,hB,huR,huI,hBZ⟩,_⟩
    exact actual_origin_cubic_center_recovers_atlas_index s S hN' B D' b ab' hB hD' u y'
      huR huI hyR' hyI' (hBZ.symm.trans hz)

private theorem origin_klein_convexHull_image_closedDisk (g : GL (Fin 2) ℝ) (L : Set ℂ)
    (hL : L ⊆ closedBall (0 : ℂ) 1) :
    kleinAction g '' convexHull ℝ L = convexHull ℝ (kleinAction g '' L) := by
  let D := closedBall (0 : ℂ) 1
  have hSub (a : GL (Fin 2) ℝ) (U : Set ℂ) (hU : U ⊆ D) :
      kleinAction a '' convexHull ℝ U ⊆ convexHull ℝ (kleinAction a '' U) := by
    apply fractionalAffine_image_convexHull_subset (kleinActionNumer a) (kleinActionDenom a)
      (kleinActionNumer_combo a) (kleinActionDenom_combo a) D (convex_closedBall _ _) _ U hU
    intro x hx
    exact kleinActionDenom_pos_closed a x
      (by simpa only [D,mem_closedBall,dist_zero_right] using hx)
  apply Subset.antisymm (hSub g L hL)
  have hImage : kleinAction g '' L ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact kleinAction_maps_closedDisk g (hL hx)
  have hInverse : kleinAction g⁻¹ '' (kleinAction g '' L) = L := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa only [kleinAction_inv_closedDisk g (hL ha)] using ha
    · intro hx
      exact ⟨x,hx,kleinAction_inv_closedDisk g (hL hx)⟩
  intro z hz
  have hzB : z ∈ D := convexHull_min hImage (convex_closedBall _ _) hz
  have hInv := hSub g⁻¹ (kleinAction g '' L) hImage ⟨z,hz,rfl⟩
  rw [hInverse] at hInv
  exact ⟨kleinAction g⁻¹ z,hInv,by simpa only [inv_inv] using kleinAction_inv_closedDisk g⁻¹ hzB⟩

/-- A correspondence of the original ideal corners transports the entire
actual developed triangle, including all three of its original sides. -/
theorem actual_origin_klein_atlas_tile_transport_of_corners (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (D : Vertex (.inl t.val) × R.cusps.lift.group)
    (D' : Vertex (.inl s.val) × S.cusps.lift.group)
    (h : range (finiteOriginKleinTileCorner s S D') =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) ''
        range (finiteOriginKleinTileCorner t R D)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) '' finiteOriginKleinAtlasTile t R D =
      finiteOriginKleinAtlasTile s S D' := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let L := range (finiteOriginKleinTileCorner t R D)
  have hL : L ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨j,rfl⟩
    rw [mem_closedBall,dist_zero_right,finiteOriginKleinTileCorner_norm]
  have hHull := origin_klein_convexHull_image_closedDisk g L hL
  change kleinAction g '' (ball (0 : ℂ) 1 ∩ convexHull ℝ L) =
    ball (0 : ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner s S D'))
  rw [h,←hHull]
  ext z
  constructor
  · rintro ⟨x,⟨hBall,hHull⟩,rfl⟩
    exact ⟨kleinAction_mem_ball g hBall,⟨x,hHull,rfl⟩⟩
  · rintro ⟨hBall,⟨x,hx,rfl⟩⟩
    have hxC : x ∈ closedBall (0 : ℂ) 1 := convexHull_min hL (convex_closedBall _ _) hx
    have hxB := kleinAction_mem_ball g⁻¹ hBall
    rw [kleinAction_inv_closedDisk g hxC] at hxB
    exact ⟨x,⟨hxB,hx⟩,rfl⟩

end WP.V5.Brownian.BC
