import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinIntrinsicRoof
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinBoundaryTransport
import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction

/-! The actual roof transforms by the same projective factor as the
complete intrinsic boundary decoration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- The projective pullback of one actual atlas plane obeys affine
interpolation on the entire closed Klein disk. -/
theorem actual_origin_atlas_plane_pullback_combo (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (D : Vertex (.inl t.val) × R.cusps.lift.group)
    (g : GL (Fin 2) ℝ) (x y : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1)
    (hy : y ∈ closedBall (0 : ℂ) 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let F (z : ℂ) := kleinActionDenom g z * finiteOriginKleinAtlasPlane t R D (kleinAction g z)
    F (a • x + b • y) = a * F x + b * F y := by
  intro F
  let P := finiteOriginKleinAtlasPlane t R D
  have hPlane (q : ℂ) : P q = P 0 + (P 1 - P 0) * q.re + (P Complex.I - P 0) * q.im := by
    simp only [P,finiteOriginKleinAtlasPlane,finiteOriginKleinTilePlane,kleinTrianglePlane,
      orient,cross,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,div_eq_mul_inv]
    ring
  let d := kleinActionDenom g
  let n := kleinActionNumer g
  let E (z : ℂ) := P 0 * d z + (P 1 - P 0) * (n z).re + (P Complex.I - P 0) * (n z).im
  have hFE (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : F z = E z := by
    have hnz : d z ≠ 0 := (kleinActionDenom_pos_closed g z
      (by simpa only [mem_closedBall,dist_zero_right] using hz)).ne'
    change d z * P (kleinAction g z) = E z
    rw [hPlane]
    change d z * (P 0 + (P 1 - P 0) * ((d z)⁻¹ • n z).re +
      (P Complex.I - P 0) * ((d z)⁻¹ • n z).im) = E z
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,E]
    field_simp [hnz]
  have hZ := convex_closedBall (0 : ℂ) 1 hx hy ha hb hab
  rw [hFE _ hZ,hFE _ hx,hFE _ hy]
  unfold E d n
  rw [kleinActionDenom_combo g x y a b hab,kleinActionNumer_combo g x y a b hab]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
  ring

set_option maxHeartbeats 1650000 in
-- Actual source and image interpolation tiles give the two affine bounds.
/-- Projectively transporting the original boundary weights transports
the entire actual roofs in the open Klein disk. -/
theorem actual_origin_roof_transport_of_boundary_weight (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (g : GL (Fin 2) ℝ)
    (α : ℝ) (hα : 0 < α)
    (hWeight : ∀ q ∈ closedBall (0 : ℂ) 1,
      kleinActionDenom g q * finiteOriginKleinWeight s S (kleinAction g q) =
        2 * α * finiteOriginKleinWeight t R q)
    (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    kleinActionDenom g q * finiteOriginKleinRoof s S (kleinAction g q) =
      2 * α * finiteOriginKleinRoof t R q := by
  let K := kleinAction g
  let J := kleinAction g⁻¹
  let E := closedBall (0 : ℂ) 1
  have hqE : q ∈ E := ball_subset_closedBall hq
  have hKq : K q ∈ ball (0 : ℂ) 1 := kleinAction_mem_ball g hq
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  obtain ⟨B,hB⟩ := finiteOriginKleinAtlasTiles_cover s S (K q) hKq
  let P := finiteOriginKleinAtlasPlane t R A
  let Q := finiteOriginKleinAtlasPlane s S B
  let G := finiteOriginKleinTileCorner t R A
  let H := finiteOriginKleinTileCorner s S B
  let d := kleinActionDenom g
  let L (z : ℂ) := d z * Q (K z) - 2 * α * P z
  have hL (x y : ℂ) (hx : x ∈ E) (hy : y ∈ E) (a b : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      L (a • x + b • y) = a * L x + b * L y := by
    have hQ := actual_origin_atlas_plane_pullback_combo s S B g x y hx hy a b ha hb hab
    change d (a • x + b • y) * Q (K (a • x + b • y)) =
      a * (d x * Q (K x)) + b * (d y * Q (K y)) at hQ
    have hP : P (a • x + b • y) = a * P x + b * P y :=
      kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hab
    dsimp only [L]
    rw [hP,hQ]
    ring
  have hE : Convex ℝ E := convex_closedBall _ _
  have hPosConv : Convex ℝ {z ∈ E | 0 ≤ L z} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hE hx.1 hy.1 ha hb hab,?_⟩
    rw [hL x y hx.1 hy.1 a b ha hb hab]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  have hNegConv : Convex ℝ {z ∈ E | L z ≤ 0} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hE hx.1 hy.1 ha hb hab,?_⟩
    rw [hL x y hx.1 hy.1 a b ha hb hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.2)
  have hNormA (j : Fin 3) : ‖G j‖ = 1 := finiteOriginKleinTileCorner_norm t R A j
  have hNormB (j : Fin 3) : ‖H j‖ = 1 := finiteOriginKleinTileCorner_norm s S B j
  have hClosed (z : ℂ) (hz : ‖z‖ = 1) : z ∈ E :=
    mem_closedBall.mpr (by rw [dist_zero_right,hz])
  have hFirst : 0 ≤ L q := by
    have hAll : range G ⊆ {z ∈ E | 0 ≤ L z} := by
      rintro _ ⟨j,rfl⟩
      have hG := hClosed _ (hNormA j)
      have hK : ‖K (G j)‖ = 1 := (kleinAction_norm_one_iff g (hNormA j).le).mpr (hNormA j)
      refine ⟨hG,?_⟩
      have hPoint := actual_finite_origin_weight_le_atlas_plane s S B (K (G j)) hK
      have hP : P (G j) = finiteOriginKleinWeight t R (G j) :=
        finiteOriginKleinTilePlane_eval t R _ j
      change 0 ≤ d (G j) * Q (K (G j)) - 2 * α * P (G j)
      rw [hP,←hWeight _ hG]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hPoint
        (kleinActionDenom_pos_closed g _ (hNormA j).le).le)
    exact (convexHull_min hAll hPosConv hA.2).2
  have hSecond : L q ≤ 0 := by
    have hAll : J '' range H ⊆ {z ∈ E | L z ≤ 0} := by
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      have hH := hClosed _ (hNormB j)
      have hJ := kleinAction_maps_closedDisk g⁻¹ hH
      have hJN : ‖J (H j)‖ = 1 := (kleinAction_norm_one_iff g⁻¹ (hNormB j).le).mpr (hNormB j)
      let x := J (H j)
      have hK : K x = H j := by
        simpa only [K,x,J,inv_inv] using kleinAction_inv_closedDisk g⁻¹ hH
      refine ⟨hJ,?_⟩
      have hPoint := actual_finite_origin_weight_le_atlas_plane t R A x hJN
      have hQ : Q (K x) = finiteOriginKleinWeight s S (K x) := by
        rw [hK]
        exact finiteOriginKleinTilePlane_eval s S _ j
      change d x * Q (K x) - 2 * α * P x ≤ 0
      rw [hQ,hWeight x hJ]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hPoint (mul_nonneg zero_le_two hα.le))
    have hRange : range H ⊆ E := by rintro _ ⟨j,rfl⟩; exact hClosed _ (hNormB j)
    have hMap : J '' convexHull ℝ (range H) ⊆ convexHull ℝ (J '' range H) := by
      apply fractionalAffine_image_convexHull_subset (kleinActionNumer g⁻¹) (kleinActionDenom g⁻¹)
        (kleinActionNumer_combo g⁻¹) (kleinActionDenom_combo g⁻¹) E hE _ _ hRange
      intro u hu
      exact kleinActionDenom_pos_closed g⁻¹ u
        (by simpa only [E,mem_closedBall,dist_zero_right] using hu)
    have hPull := hMap ⟨K q,hB.2,rfl⟩
    change kleinAction g⁻¹ (kleinAction g q) ∈ _ at hPull
    rw [kleinAction_inv_closedDisk g hqE] at hPull
    exact (convexHull_min hAll hNegConv hPull).2
  rw [finiteOriginKleinRoof_eq_plane_all s S B (K q) hB,
    finiteOriginKleinRoof_eq_plane_all t R A q hA]
  exact sub_eq_zero.mp (le_antisymm hSecond hFirst)

/-- Under a true marked-origin isometry, the boundary weights and the
actual open disk roof have one common projective scale. -/
theorem actual_origin_boundary_weight_and_roof_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (s.val.1.numLeaves+2) := ⟨s.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    kleinAction g (originKleinPole C⁻¹) = originKleinPole C'⁻¹ →
    ∃ α : ℝ, 0 < α ∧
      (∀ q ∈ closedBall (0 : ℂ) 1,
        kleinActionDenom g q * finiteOriginKleinWeight s S (kleinAction g q) =
          2 * α * finiteOriginKleinWeight t R q) ∧
      ∀ q ∈ ball (0 : ℂ) 1,
        kleinActionDenom g q * finiteOriginKleinRoof s S (kleinAction g q) =
          2 * α * finiteOriginKleinRoof t R q := by
  intro i j C C' g hPole
  obtain ⟨α,hα,hWeight⟩ := actual_origin_boundary_weight_transport t s R S A e he hPole
  exact ⟨α,hα,hWeight,fun q hq => actual_origin_roof_transport_of_boundary_weight
    t s R S g α hα hWeight q hq⟩

end WP.V5.Brownian.BC
