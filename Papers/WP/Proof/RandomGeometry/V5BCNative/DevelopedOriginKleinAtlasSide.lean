import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasTiles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualSideIncidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldSewing

/-! Every side of the original lifted atlas has its true neighboring plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The exact plane assigned to a fixed original vertex and lift. -/
def finiteOriginKleinAtlasPlane (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) : ℂ → ℝ :=
  finiteOriginKleinTilePlane t R ((a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1)

private theorem actual_leaf_translation_ideal_endpoints :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ leafTranslationSL
    kleinAction g (triangleKleinCorner 0) = triangleKleinCorner 1 ∧
      kleinAction g (triangleKleinCorner 2) = triangleKleinCorner 2 := by
  intro g
  have hg (i j : Fin 2) : g i j = leafTranslationSL i j := rfl
  constructor <;> apply Complex.ext <;>
    norm_num [triangleKleinCorner,kleinAction,fractionalAffine,kleinActionNumer,
      kleinActionDenom,g,hg,leafTranslationSL]

private theorem actual_folded_side_plane_partner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (hLeaf : IsLeaf (.inl t.val) a.1) (j : Fin 3) (hj : j ≠ 0) :
    let G := finiteOriginKleinTileCorner t R a
    ∃ b : Vertex (.inl t.val) × R.cusps.lift.group, ∃ k : Fin 3,
      let H := finiteOriginKleinTileCorner t R b
      G j = H (k+1) ∧ G (j+1) = H k ∧
      EqOn (finiteOriginKleinAtlasPlane t R a) (finiteOriginKleinAtlasPlane t R b) (ball (0:ℂ) 1) := by
  intro G
  let S := finiteOriginKleinChart t R a.1
  let B := (a.2:SL(2,ℝ))*S
  let A := Matrix.SpecialLinearGroup.mapGL ℝ B
  let T := Matrix.SpecialLinearGroup.mapGL ℝ leafTranslationSL
  let v := R.leafLabels.symm ⟨a.1,hLeaf⟩
  have hv : (R.leafLabels v).val = a.1 :=
    congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨a.1,hLeaf⟩)
  have hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels v).val := by
    rw [hv]
    exact finiteOriginKleinChart_mk t R a.1
  have hG (i : Fin 3) : G i = kleinAction A (triangleKleinCorner i) := rfl
  have hC (i : Fin 3) : triangleKleinCorner i ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le
  have hStep (n : ℤ) := actual_finite_folded_partner_coplanar t R v S hS a.2 n
  have hRotate₀ : kleinAction T (triangleKleinCorner 0) = triangleKleinCorner 1 :=
    actual_leaf_translation_ideal_endpoints.1
  have hRotate₂ : kleinAction T (triangleKleinCorner 2) = triangleKleinCorner 2 :=
    actual_leaf_translation_ideal_endpoints.2
  have hInv₁ : kleinAction T⁻¹ (triangleKleinCorner 1) = triangleKleinCorner 0 := by
    rw [←hRotate₀,kleinAction_inv_closedDisk _ (hC 0)]
  have hInv₂ : kleinAction T⁻¹ (triangleKleinCorner 2) = triangleKleinCorner 2 := by
    conv_lhs => rw [←hRotate₂]
    exact kleinAction_inv_closedDisk T (hC 2)
  have hQ (e : R.cusps.lift.group) (n : ℤ) (i : Fin 3)
      (he : (QuotientGroup.mk ((e:SL(2,ℝ))*S):PSL2) = QuotientGroup.mk (B*leafTranslationSL^n)) :
      finiteOriginKleinTileCorner t R (a.1,e) i =
        kleinAction A (kleinAction (T^n) (triangleKleinCorner i)) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((e:SL(2,ℝ))*S))
      (triangleKleinCorner i) = _
    rw [slKleinAction_eq_of_mk_eq_closed _ _ he (hC i),
      slKleinAction_mul_closed _ _ (hC i),map_zpow]
  have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with rfl | rfl
  · obtain ⟨e,he,hEq⟩ := hStep 1
    refine ⟨(a.1,e),2,?_,?_,hEq⟩
    · change G 1 = finiteOriginKleinTileCorner t R (a.1,e) 0
      rw [hG,hQ e 1 0 he,zpow_one,hRotate₀]
    · change G 2 = finiteOriginKleinTileCorner t R (a.1,e) 2
      rw [hG,hQ e 1 2 he,zpow_one,hRotate₂]
  · obtain ⟨e,he,hEq⟩ := hStep (-1)
    refine ⟨(a.1,e),1,?_,?_,hEq⟩
    · change G 2 = finiteOriginKleinTileCorner t R (a.1,e) 2
      rw [hG,hQ e (-1) 2 he,zpow_neg,zpow_one,hInv₂]
    · change G 0 = finiteOriginKleinTileCorner t R (a.1,e) 1
      rw [hG,hQ e (-1) 1 he,zpow_neg,zpow_one,hInv₁]

private theorem actual_ordinary_atlas_side_plane_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (q : ℂ) :
    let P := finiteOriginKleinAtlasPlane t R (v,d)
    let Q := finiteOriginKleinAtlasPlane t R (w,d)
    let G := finiteOriginKleinTileCorner t R (v,d)
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) := by
  intro P Q G
  let S := finiteOriginKleinChart t R v
  let T := finiteOriginKleinChart t R w
  have hS := finiteOriginKleinChart_mk t R v
  have hT := finiteOriginKleinChart_mk t R w
  cases hV : vertexAngles (.inl t.val) v with
  | none =>
      cases hW : vertexAngles (.inl t.val) w with
      | none =>
          exact actual_folded_seam_plane_order t R v w hV hW j k hSide S T hS hT d q
      | some ef =>
          exact actual_mixed_seam_plane_order t R v w ef (Or.inr ⟨hV,hW⟩)
            j k hSide S T hS hT d q
  | some ab =>
      cases hW : vertexAngles (.inl t.val) w with
      | none =>
          exact actual_mixed_seam_plane_order t R v w ab (Or.inl ⟨hV,hW⟩)
            j k hSide S T hS hT d q
      | some ef =>
          exact actual_cubic_seam_plane_order t R v w ab ef hV hW j k hSide S T hS hT d q

/-- Each original side has a true atlas neighbor with the two common ideal
endpoints reversed and the roof determined by the lower of the two planes. -/
theorem actual_finiteAtlas_klein_side_partner_all (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let G := finiteOriginKleinTileCorner t R a
    let P := finiteOriginKleinAtlasPlane t R a
    ∃ b : Vertex (.inl t.val) × R.cusps.lift.group, ∃ k : Fin 3,
      let H := finiteOriginKleinTileCorner t R b
      let Q := finiteOriginKleinAtlasPlane t R b
      G j = H (k+1) ∧ G (j+1) = H k ∧
      ∀ q ∈ ball (0:ℂ) 1,
        (0 ≤ orient (G j) (G (j+1)) q → P q ≤ Q q) ∧
          (orient (G j) (G (j+1)) q ≤ 0 → Q q ≤ P q) := by
  intro G P
  rcases a with ⟨v,d⟩
  let S := finiteOriginKleinChart t R v
  have hS := finiteOriginKleinChart_mk t R v
  rcases actual_finiteAtlas_side_incidence t.val v j with
    ⟨w,k,hSide⟩ | ⟨w,k,hSide⟩ | ⟨hLeaf,hJ⟩
  · let T := finiteOriginKleinChart t R w
    have hT := finiteOriginKleinChart_mk t R w
    have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
      S T (d:SL(2,ℝ)) hS hT
    refine ⟨(w,d),k,hSeam.1,hSeam.2.1,fun q _ => ?_⟩
    have hDir := actual_ordinary_atlas_side_plane_order t R v w j k hSide d q
    exact ⟨hDir.1.mpr,hDir.2.mpr⟩
  · let T := finiteOriginKleinChart t R w
    let H := finiteOriginKleinTileCorner t R (w,d)
    have hT := finiteOriginKleinChart_mk t R w
    have hSeam := actual_finite_klein_seam_corners R.geometry.atlas w v k j hSide
      T S (d:SL(2,ℝ)) hT hS
    have h₀ : H k = G (j+1) := hSeam.1
    have h₁ : H (k+1) = G j := hSeam.2.1
    refine ⟨(w,d),k,h₁.symm,h₀.symm,fun q _ => ?_⟩
    have hDir := actual_ordinary_atlas_side_plane_order t R w v k j hSide d q
    change (_ ↔ 0 ≤ orient (H k) (H (k+1)) q) ∧
      (_ ↔ orient (H k) (H (k+1)) q ≤ 0) at hDir
    rw [h₀,h₁,orient_reverse,neg_nonneg,neg_nonpos] at hDir
    exact ⟨hDir.2.mpr,hDir.1.mpr⟩
  · obtain ⟨b,k,h₀,h₁,hEq⟩ := actual_folded_side_plane_partner t R (v,d) hLeaf j hJ
    refine ⟨b,k,h₀,h₁,fun q hq => ?_⟩
    have he := hEq hq
    exact ⟨fun _ => he.le,fun _ => he.ge⟩

/-- Every side of a true cubic has a real neighboring plane whose signed
comparison is strict off the original common ideal line. -/
theorem actual_finiteAtlas_klein_cubic_side_strict (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (d : R.cusps.lift.group)
    (hV : (vertexAngles (.inl t.val) v).isSome) (j : Fin 3) :
    let G := finiteOriginKleinTileCorner t R (v,d)
    let P := finiteOriginKleinAtlasPlane t R (v,d)
    ∃ b : Vertex (.inl t.val) × R.cusps.lift.group,
      let Q := finiteOriginKleinAtlasPlane t R b
      ∀ q : ℂ, P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q := by
  intro G P
  rcases actual_finiteAtlas_side_incidence t.val v j with
    ⟨w,k,hSide⟩ | ⟨w,k,hSide⟩ | ⟨hLeaf,_⟩
  · exact ⟨(w,d),fun q => (actual_ordinary_atlas_side_plane_order t R v w j k hSide d q).1⟩
  · let H := finiteOriginKleinTileCorner t R (w,d)
    have hSeam := actual_finite_klein_seam_corners R.geometry.atlas w v k j hSide
      (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
      (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
    have h₀ : H k = G (j+1) := hSeam.1
    have h₁ : H (k+1) = G j := hSeam.2.1
    refine ⟨(w,d),fun q => ?_⟩
    have hOrd := (actual_ordinary_atlas_side_plane_order t R w v k j hSide d q).2
    change (_ ↔ orient (H k) (H (k+1)) q ≤ 0) at hOrd
    rwa [h₀,h₁,orient_reverse,neg_nonpos] at hOrd
  · have h : vertexAngles (.inl t.val) v = none := hLeaf
    simp [h] at hV


/-- The original ordinary seam separates the two affine planes, with
equality exactly on the true common line. -/
theorem actual_finiteAtlas_ordinary_klein_side_order_all (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (q : ℂ) :
    let P := finiteOriginKleinAtlasPlane t R (v,d)
    let Q := finiteOriginKleinAtlasPlane t R (w,d)
    let G := finiteOriginKleinTileCorner t R (v,d)
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) :=
  actual_ordinary_atlas_side_plane_order t R v w j k hSide d q


/-- The actual period of a folded triangle identifies the two origin
ends and fixes the original folded ideal cusp. -/
theorem actual_fold_translation_klein_corner_images :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ leafTranslationSL
    kleinAction g (triangleKleinCorner 0) = triangleKleinCorner 1 ∧
      kleinAction g (triangleKleinCorner 2) = triangleKleinCorner 2 :=
  actual_leaf_translation_ideal_endpoints

theorem actual_finiteAtlas_klein_side_partner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let G := finiteOriginKleinTileCorner t R a
    let P := finiteOriginKleinAtlasPlane t R a
    ∃ b : Vertex (.inl t.val) × R.cusps.lift.group, ∃ k : Fin 3,
      let H := finiteOriginKleinTileCorner t R b
      let Q := finiteOriginKleinAtlasPlane t R b
      G j = H (k+1) ∧ G (j+1) = H k ∧
      ∀ q ∈ ball (0:ℂ) 1,
        (0 ≤ orient (G j) (G (j+1)) q → P q ≤ Q q) ∧
          (orient (G j) (G (j+1)) q ≤ 0 → Q q ≤ P q) :=
  actual_finiteAtlas_klein_side_partner_all t R a j

theorem actual_finiteAtlas_ordinary_klein_side_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (q : ℂ) :
    let P := finiteOriginKleinAtlasPlane t R (v,d)
    let Q := finiteOriginKleinAtlasPlane t R (w,d)
    let G := finiteOriginKleinTileCorner t R (v,d)
    (P q ≤ Q q ↔ 0 ≤ orient (G j) (G (j+1)) q) ∧
      (Q q ≤ P q ↔ orient (G j) (G (j+1)) q ≤ 0) :=
  actual_finiteAtlas_ordinary_klein_side_order_all t R v w j k hSide d q

end WP.V5.Brownian.BC
