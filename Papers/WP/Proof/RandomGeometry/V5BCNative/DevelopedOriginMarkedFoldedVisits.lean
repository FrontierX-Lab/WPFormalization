import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRootArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedRedCornerOrder

/-! The two marked visits of a folded leaf join at their common actual
ideal end, with the specified cubic intervals on either side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The side-(k) outgoing corner of the actual cubic neighbor opens
the first red visit to the folded leaf. The fold itself supplies the
incoming frame on the other side of the same ideal real endpoint. -/
theorem actual_finite_folded_marked_root_visit_intervals (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (d δ : R.cusps.lift.group) (y : ℍ)
    (hy : finiteOriginKleinDualCenter t R (w,d) = klein y) :
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
    let r := q.re/(1-q.im)
    let E := klein ⁻¹' segment ℝ (klein y) (G 2)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I →
    ∃ ε : R.cusps.lift.group, let T := P⁻¹*(ε:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = q ∧ q ≠ Complex.I ∧
      (S • y).re < r ∧ r < (T • y).re ∧
      (∀ z ∈ E, S • z ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        T • z ∈ frontier (originHeightCell R.cusps.lift.group P)) ∧
      ((fun z : ℍ => (S • z).re) '' E) = Ico (S • y).re r ∧
      ((fun z : ℍ => (T • z).re) '' E) = Ioc r (T • y).re := by
  intro P v G H S q r E hInf
  have hv : vertexAngles (.inl t.val) v = none := (R.leafLabels i).property
  have hp : finiteOriginKleinDualCenter t R (v,d) = G 2 := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
    simpa only [hv] using h
  have hCorners : G 0 = H (k+1) ∧ G 1 = H k := by
    rcases hSide with h | h
    · have hc := actual_finite_klein_seam_corners R.geometry.atlas v w 0 k h
        (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
      exact ⟨hc.1,hc.2.1⟩
    · have hc := actual_finite_klein_seam_corners R.geometry.atlas w v k 0 h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      exact ⟨hc.2.1.symm,hc.1.symm⟩
  have hS : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I :=
    (congrArg _ hCorners.1).trans hInf
  obtain ⟨g,hG,hFix⟩ := actual_finite_folded_leaf_cyclic_corner_transfer t R i d
  let ε := δ*g⁻¹
  let T := P⁻¹*(ε:SL(2,ℝ))
  let J := Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))
  have hT : T = S*(g:SL(2,ℝ))⁻¹ := by
    simp only [T,S,ε,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
  have hBall (j : Fin 3) : G j ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (finiteOriginKleinTileCorner_norm t R (v,d) j).le
  have hInv : kleinAction J⁻¹ (G 1) = G 0 := by
    have h := kleinAction_inv_closedDisk J (hBall 0)
    change kleinAction J (G 0) = G 1 at hG
    rwa [hG] at h
  have hTInf : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 1) = Complex.I := by
    rw [hT,slKleinAction_mul_closed _ _ (hBall 1),map_inv,show
      (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ)))⁻¹ = J⁻¹ from rfl,hInv]
    exact hS
  have hHt : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I :=
    (congrArg _ hCorners.2.symm).trans hTInf
  have hQ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = q := by
    have hx := kleinAction_inv_closedDisk J (hBall 2)
    change kleinAction J (G 2) = G 2 at hFix
    rw [hFix] at hx
    rw [hT,slKleinAction_mul_closed _ _ (hBall 2),map_inv,show
      (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ)))⁻¹ = J⁻¹ from rfl,hx]
  have hRed (z : ℍ) (hz : z ∈ E) :
      S • z ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        T • z ∈ frontier (originHeightCell R.cusps.lift.group P) := by
    change klein z ∈ segment ℝ (klein y) (G 2) at hz
    rcases hSide with h | h
    · obtain ⟨_,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc
        t R hN v w 0 k h d δ ε hS hTInf
      have ha := hArc z (by rw [hp,hy,segment_symm]; exact hz)
      exact ⟨ha.1,ha.2.1⟩
    · obtain ⟨_,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc
        t R hN w v k 0 h d ε δ hHt hInf
      have ha := hArc z (by rwa [hp,hy])
      exact ⟨ha.2.1,ha.1⟩
  have hNorm : ‖G 2‖ = 1 := finiteOriginKleinTileCorner_norm t R (v,d) 2
  have hWₛ := finiteOrigin_root_red_ray_abscissas_under_frame t R y (G 2) hNorm S
    (fun z hz => (hRed z hz).1)
  have hWₜ := finiteOrigin_root_red_ray_abscissas_under_frame t R y (G 2) hNorm T
    (fun z hz => (hRed z hz).2)
  dsimp only at hWₛ hWₜ
  rw [hQ] at hWₜ
  have hOut : (k+1)+2 = k := by fin_cases k <;> decide
  have hSze (z : ℍ) (hz : z ∈ E) (hne : z ≠ y) : (S • y).re < (S • z).re := by
    have ha := (actual_finite_marked_cubic_corner_strict_in_out t R hN w ab hw d δ (k+1) y hy hInf).2
      v 0 z hne (by rw [hp]; exact hz)
    exact (ha.2 (by rw [hOut]; exact hSide.symm)).2
  have hTze (z : ℍ) (hz : z ∈ E) (hne : z ≠ y) : (T • z).re < (T • y).re := by
    have ha := (actual_finite_marked_cubic_corner_strict_in_out t R hN w ab hw d ε k y hy hHt).2
      v 0 z hne (by rw [hp]; exact hz)
    exact (ha.1 hSide.symm).2
  have hOrder (A : SL(2,ℝ))
      (hImage : ((fun z : ℍ => (A • z).re) '' E) =
        {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*(A • y).re+θ*r})
      (hne : (A • y).re ≠ r) :
      (∀ z ∈ E, z ≠ y → (A • y).re < (A • z).re) → (A • y).re < r := by
    intro hStrict
    let s := (A • y).re
    let x := (s+r)/2
    have hx : x ∈ ((fun z : ℍ => (A • z).re) '' E) := by
      rw [hImage]
      exact ⟨1/2,⟨by norm_num,by norm_num⟩,by dsimp only [x,s]; ring⟩
    obtain ⟨z,hz,hz'⟩ := hx
    change (A • z).re = x at hz'
    have hn : z ≠ y := by
      intro he
      rw [he] at hz'
      apply hne
      change s = x at hz'
      dsimp only [x] at hz'
      change s = r
      linarith only [hz']
    have h := hStrict z hz hn
    change s < (A • z).re at h
    rw [hz'] at h
    dsimp only [x] at h
    linarith only [h]
  have hOrdS : (S • y).re < r := hOrder S hWₛ.2.2 hWₛ.2.1 hSze
  have hOrdT : r < (T • y).re := by
    let s := (T • y).re
    let x := (s+r)/2
    have hx : x ∈ ((fun z : ℍ => (T • z).re) '' E) := by
      rw [hWₜ.2.2]
      exact ⟨1/2,⟨by norm_num,by norm_num⟩,by dsimp only [x,s]; ring⟩
    obtain ⟨z,hz,hz'⟩ := hx
    change (T • z).re = x at hz'
    have hn : z ≠ y := by
      intro he
      rw [he] at hz'
      apply hWₜ.2.1
      change s = x at hz'
      dsimp only [x] at hz'
      change s = r
      linarith only [hz']
    have h := hTze z hz hn
    change (T • z).re < s at h
    rw [hz'] at h
    dsimp only [x] at h
    linarith only [h]
  refine ⟨ε,hHt,hQ,hWₛ.1,hOrdS,hOrdT,hRed,?_⟩
  constructor
  · rw [hWₛ.2.2]
    ext x
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      constructor
      · nlinarith only [mul_nonneg hθ.1 (sub_nonneg.mpr hOrdS.le)]
      · nlinarith only [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hOrdS)]
    · intro hx
      let θ := (x-(S • y).re)/(r-(S • y).re)
      refine ⟨θ,⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hOrdS.le),?_⟩,?_⟩
      · exact (div_lt_one (sub_pos.mpr hOrdS)).mpr (sub_lt_sub_right hx.2 _)
      · dsimp only [θ]
        field_simp [(sub_pos.mpr hOrdS).ne']
        ring
  · rw [hWₜ.2.2]
    ext x
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      constructor
      · nlinarith only [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hOrdT)]
      · nlinarith only [mul_nonneg hθ.1 (sub_nonneg.mpr hOrdT.le)]
    · intro hx
      let θ := ((T • y).re-x)/((T • y).re-r)
      refine ⟨θ,⟨div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hOrdT.le),?_⟩,?_⟩
      · exact (div_lt_one (sub_pos.mpr hOrdT)).mpr (sub_lt_sub_left hx.1 _)
      · dsimp only [θ]
        field_simp [(sub_pos.mpr hOrdT).ne']
        ring

end WP.V5.Brownian.BC
