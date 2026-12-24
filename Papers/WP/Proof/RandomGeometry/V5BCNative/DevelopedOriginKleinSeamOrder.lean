import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicSeam
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldPlane

/-! The actual two-plane minimum across an original seam with cubic incidence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot
open WP.V5.Local WP.V5.Local.Representation

/-- The exact seam-normal coefficient computed from one off-edge value,
for any two true lifted atlas triangles joined along an ordinary seam. -/
theorem actual_ordinary_seam_plane_difference (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (S T : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v)
    (hT : (QuotientGroup.mk T:PSL2) = R.geometry.atlas.chart w) (d : R.cusps.lift.group)
    (r q : ℂ) :
    let B := (d:SL(2,ℝ))*S
    let C := (d:SL(2,ℝ))*T
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i)
    let P := finiteOriginKleinTilePlane t R B
    let Q := finiteOriginKleinTilePlane t R C
    orient (G j) (G (j+1)) r ≠ 0 →
    Q q-P q = ((Q r-P r)/orient (G j) (G (j+1)) r)*orient (G j) (G (j+1)) q := by
  intro B C G P Q hArea
  let H (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C) (triangleKleinCorner i)
  let W := finiteOriginKleinWeight t R
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
    (d:SL(2,ℝ)) hS hT
  have hG (i : Fin 3) : P (G i) = W (G i) := finiteOriginKleinTilePlane_eval t R B i
  have hH (i : Fin 3) : Q (H i) = W (H i) := finiteOriginKleinTilePlane_eval t R C i
  have h₀ : P (G j) = Q (G j) := by
    rw [hG,show G j = H (k+1) from hSeam.1,hH]
  have h₁ : P (G (j+1)) = Q (G (j+1)) := by
    rw [hG,show G (j+1) = H k from hSeam.2.1,hH]
  exact kleinTrianglePlane_seam_difference (G j) (G (j+1)) r hArea
    (G 0) (G 1) (G 2) (H 0) (H 1) (H 2)
    (W (G 0)) (W (G 1)) (W (G 2)) (W (H 0)) (W (H 1)) (W (H 2)) h₀ h₁ q

private theorem plane_order_of_seam_difference {p q s a : ℝ} (ha : 0 < a)
    (he : q-p = a*s) : (p ≤ q ↔ 0 ≤ s) ∧ (q ≤ p ↔ s ≤ 0) := by
  constructor
  · rw [←sub_nonneg,he,mul_nonneg_iff_of_pos_left ha]
  · rw [←sub_nonpos,he]
    constructor
    · intro hn
      by_contra! hs
      exact hn.not_gt (mul_pos ha hs)
    · intro hs
      exact mul_nonpos_of_nonneg_of_nonpos ha.le hs

/-- At a true cubic-to-cubic seam the roof equals the lower plane on
either side, with equality exactly on the common affine line. -/
theorem actual_cubic_seam_plane_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (S T : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v)
    (hT : (QuotientGroup.mk T:PSL2) = R.geometry.atlas.chart w) (d : R.cusps.lift.group)
    (q : ℂ) :
    let B := (d:SL(2,ℝ))*S
    let C := (d:SL(2,ℝ))*T
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i)
    let P := finiteOriginKleinTilePlane t R B
    let Q := finiteOriginKleinTilePlane t R C
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) := by
  intro B C G P Q
  let r := G (j+2)
  have hs : 0 < orient (G j) (G (j+1)) r :=
    (actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
      (d:SL(2,ℝ)) hS hT).2.2.1
  have hp : P r < Q r :=
    actual_cubic_seam_third_plane_strict t R v w ab ef hV hW j k hSide S T hS hT d
  have hDiff : Q q-P q = ((Q r-P r)/orient (G j) (G (j+1)) r)*orient (G j) (G (j+1)) q :=
    actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r q hs.ne'
  have hcoef : 0 < (Q r-P r)/orient (G j) (G (j+1)) r := div_pos (sub_pos.mpr hp) hs
  exact plane_order_of_seam_difference hcoef hDiff

private theorem actual_leaf_parent_side_zero (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (hv : IsLeaf (.inl t.val) v) : j = 0 := by
  obtain ⟨_,p,hwp,hRoot | ⟨a,b,rfl,hvA,_⟩⟩ := hSide
  · exact hRoot.2.2
  · have hValid : ValidAddress (.inl t.val) (a++[b]) := by
      have he := w.property
      rwa [hwp] at he
    have hNone : vertexAngles (.inl t.val) v = none := hv
    have ht : (trace (.inl t.val) a).bind (fun q => nodeAngles (.inl t.val) q.1) = none := by
      simpa only [vertexAngles,hvA,Option.bind_some] using hNone
    have hp : (trace (.inl t.val) (a++[b])).isSome := hValid
    have he : trace (.inl t.val) (a++[b]) = (trace (.inl t.val) a).bind
        (fun q => (nextState (.inl t.val) b q.1).map (fun r => (r.1,q.2+r.2))) := by
      simp [trace,List.foldl_append]
    rw [he] at hp
    cases htr : trace (.inl t.val) a with
    | none => simp [htr] at hp
    | some r =>
        rcases r with ⟨state,label⟩
        cases state with
        | spine i => simp [htr,nextState] at hp
        | finite tree =>
            cases tree with
            | nil => simp [htr,nextState] at hp
            | node c l r => simp [htr,nodeAngles] at ht

/-- The only ordinary side of a folded parent is its incoming side. -/
theorem actual_ordinary_parent_side_zero_of_leaf (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (hV : IsLeaf (.inl t.val) v) : j = 0 :=
  actual_leaf_parent_side_zero t v w j k hSide hV

private theorem actual_folded_tile_apex_value_zero (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {v : Vertex (.inl t.val)} (hv : IsLeaf (.inl t.val) v)
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v)
    (d : R.cusps.lift.group) :
    let B := (d:SL(2,ℝ))*S
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner 2)
    finiteOriginKleinTilePlane t R B q = 0 := by
  intro B q
  let n := R.leafLabels.symm ⟨v,hv⟩
  have hn : (R.leafLabels n).val = v :=
    congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨v,hv⟩)
  have hs : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels n).val := by rw [hn,hS]
  rw [finiteOriginKleinTilePlane_eval t R B 2]
  exact actual_finite_translated_folded_corner_weight_zero t R n S hs d

/-- The cubic and folded planes bend in the concave order on their true
common seam. The cubic support is positive at the other cusp ideal point,
whose original weight is zero. -/
theorem actual_mixed_seam_plane_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hMix : (vertexAngles (.inl t.val) v = some ab ∧ IsLeaf (.inl t.val) w) ∨
      (IsLeaf (.inl t.val) v ∧ vertexAngles (.inl t.val) w = some ab))
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (S T : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v)
    (hT : (QuotientGroup.mk T:PSL2) = R.geometry.atlas.chart w) (d : R.cusps.lift.group)
    (q : ℂ) :
    let B := (d:SL(2,ℝ))*S
    let C := (d:SL(2,ℝ))*T
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i)
    let P := finiteOriginKleinTilePlane t R B
    let Q := finiteOriginKleinTilePlane t R C
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro B C G P Q
  let H (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C) (triangleKleinCorner i)
  have hnorm (D : SL(2,ℝ)) (i : Fin 3) :
      ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ D) (triangleKleinCorner i)‖ ≤ 1 := by
    have hm : triangleKleinCorner i ∈ Metric.closedBall (0:ℂ) 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le
    simpa only [Metric.mem_closedBall,dist_zero_right] using kleinAction_maps_closedDisk _ hm
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
    (d:SL(2,ℝ)) hS hT
  rcases hMix with ⟨hv,hw⟩ | ⟨hv,hw⟩
  · let r := H (k+2)
    have hs : orient (G j) (G (j+1)) r < 0 := hSeam.2.2.2
    obtain ⟨y,_,_,hh,hSupport⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hv S hS d
    have hPos : 0 < P r := by
      change 0 < finiteOriginKleinTilePlane t R B r
      rw [hSupport]
      exact originKleinSupportPlane_pos _ hh r (hnorm C (k+2))
    have hk : k = 0 := hSide.1
    have hZero : Q r = 0 := by
      have he := actual_folded_tile_apex_value_zero t R hw T hT d
      simpa only [r,hk,zero_add] using he
    have hDiff := actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r q hs.ne
    have hcoeff : 0 < (Q r-P r)/orient (G j) (G (j+1)) r := by
      exact div_pos_of_neg_of_neg (by rw [hZero,zero_sub]; exact neg_lt_zero.mpr hPos) hs
    exact plane_order_of_seam_difference hcoeff hDiff
  · let r := G (j+2)
    have hs : 0 < orient (G j) (G (j+1)) r := hSeam.2.2.1
    obtain ⟨y,_,_,hh,hSupport⟩ := actual_finite_cubic_tile_plane_eq_support t R w ab hw T hT d
    have hPos : 0 < Q r := by
      change 0 < finiteOriginKleinTilePlane t R C r
      rw [hSupport]
      exact originKleinSupportPlane_pos _ hh r (hnorm B (j+2))
    have hj := actual_leaf_parent_side_zero t v w j k hSide hv
    have hZero : P r = 0 := by
      have he := actual_folded_tile_apex_value_zero t R hv S hS d
      simpa only [r,hj,zero_add] using he
    have hDiff := actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r q hs.ne'
    have hcoeff : 0 < (Q r-P r)/orient (G j) (G (j+1)) r := by
      exact div_pos (by rwa [hZero,sub_zero]) hs
    exact plane_order_of_seam_difference hcoeff hDiff

private theorem actual_folded_tile_plane_pos_of_ne_apex (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {v : Vertex (.inl t.val)} (hV : IsLeaf (.inl t.val) v)
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S : PSL2) = R.geometry.atlas.chart v)
    (d : R.cusps.lift.group) (q : ℂ) (hq : q ∈ Metric.closedBall (0 : ℂ) 1)
    (hNe : q ≠ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d : SL(2,ℝ))*S))
      (triangleKleinCorner 2)) :
    0 < finiteOriginKleinTilePlane t R ((d : SL(2,ℝ))*S) q := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let i := R.leafLabels.symm ⟨v, hV⟩
  have hi : (R.leafLabels i).val = v :=
    congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨v, hV⟩)
  let G := Matrix.SpecialLinearGroup.mapGL ℝ ((d : SL(2,ℝ))*S)
  let u := kleinAction G⁻¹ q
  have hu : u ∈ Metric.closedBall (0 : ℂ) 1 := kleinAction_maps_closedDisk G⁻¹ hq
  have huNorm : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have huG : kleinAction G u = q := by simpa only [inv_inv] using kleinAction_inv_closedDisk G⁻¹ hq
  have huNe : u ≠ Complex.I := by
    intro he
    exact hNe (by rw [← huG, he]; rfl)
  have huIm : u.im < 1 := by
    have hle := (Complex.abs_im_le_norm u).trans huNorm
    have hReIm := (Complex.sq_norm u).symm
    rw [Complex.normSq_apply] at hReIm
    by_contra! hh
    have hEq : u.im = 1 := le_antisymm (le_trans (le_abs_self _) hle) hh
    have hSq : ‖u‖ ^ 2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) huNorm 2
    have hr : u.re = 0 := by
      by_contra h
      nlinarith only [hSq, hReIm, hEq, sq_pos_of_ne_zero h]
    exact huNe (Complex.ext hr hEq)
  have hFrame : (QuotientGroup.mk S : PSL2) = R.geometry.atlas.chart (R.leafLabels i).val := by
    rwa [hi]
  have h := actual_finite_folded_tile_plane t R i S hFrame d u huNorm
  dsimp only at h
  change kleinActionDenom G u * finiteOriginKleinTilePlane t R ((d : SL(2,ℝ))*S)
      (kleinAction G u) = 2 * ((horocycleData (fun k =>
        finiteOriginScale t.val * vertexLambdas (.inl t.val) (R.leafLabels i).val k)).1 * (1-u.im)) at h
  rw [huG,hi] at h
  have hL (k : Fin 3) : 0 < finiteOriginScale t.val * vertexLambdas (.inl t.val) v k :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v k)
  have hs : 0 < (horocycleData (fun k =>
      finiteOriginScale t.val * vertexLambdas (.inl t.val) v k)).1 := by
    have h₀ := hL 0
    have h₁ := hL 1
    have h₂ := hL 2
    simp only [horocycleData]
    positivity
  exact (mul_pos_iff_of_pos_left (kleinActionDenom_pos_closed G u huNorm)).mp
    (h ▸ mul_pos (by norm_num) (mul_pos hs (sub_pos.mpr huIm)))

/-- The same concave crease is present between two folded tiles, including
both sides of the original smallest finite tree. -/
theorem actual_folded_seam_plane_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (hV : IsLeaf (.inl t.val) v) (hW : IsLeaf (.inl t.val) w)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (S T : SL(2,ℝ)) (hS : (QuotientGroup.mk S : PSL2) = R.geometry.atlas.chart v)
    (hT : (QuotientGroup.mk T : PSL2) = R.geometry.atlas.chart w)
    (d : R.cusps.lift.group) (q : ℂ) :
    let B := (d : SL(2,ℝ))*S
    let C := (d : SL(2,ℝ))*T
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i)
    let P := finiteOriginKleinTilePlane t R B
    let Q := finiteOriginKleinTilePlane t R C
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) := by
  intro B C G P Q
  have hj := actual_leaf_parent_side_zero t v w j k hSide hV
  have hk : k = 0 := hSide.1
  let r := G (j+2)
  have hGeo := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
    (d : SL(2,ℝ)) hS hT
  have hOrient : 0 < orient (G j) (G (j+1)) r := hGeo.2.2.1
  have hP₀ : P r = 0 := by
    have h := actual_folded_tile_apex_value_zero t R hV S hS d
    simpa only [r, hj, zero_add] using h
  have hQPos : 0 < Q r := by
    refine actual_folded_tile_plane_pos_of_ne_apex t R hW T hT d r ?_ ?_
    · apply kleinAction_maps_closedDisk
      simp only [Metric.mem_closedBall, dist_zero_right, triangleKleinCorner_norm, le_refl]
    · intro h
      have hNeg := hGeo.2.2.2
      rw [hk,zero_add] at hNeg
      have hDiff : orient (G j) (G (j+1)) r < 0 := h ▸ hNeg
      exact hOrient.not_gt hDiff
  have hDiff := actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r q hOrient.ne'
  have hCoeff : 0 < (Q r-P r)/orient (G j) (G (j+1)) r := by
    rw [hP₀,sub_zero]
    exact div_pos hQPos hOrient
  exact plane_order_of_seam_difference hCoeff hDiff

end WP.V5.Brownian.BC
