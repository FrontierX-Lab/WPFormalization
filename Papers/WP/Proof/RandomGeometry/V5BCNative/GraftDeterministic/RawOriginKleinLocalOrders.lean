import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinRoof
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinFold
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinCubicSeam
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawFiniteGraftDelaunay

/-! All actual finite graft sides give the concave order of the
correctly decorated neighboring planes, including the original folds. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath CanonicalGraftAtlas RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

private theorem plane_weak_order {P Q S A : ℝ} (hA : 0 ≤ A) (h : Q - P = A * S) :
    (0 ≤ S → P ≤ Q) ∧ (S ≤ 0 → Q ≤ P) := by
  constructor
  · intro hs
    apply sub_nonneg.mp
    rw [h]
    exact mul_nonneg hA hs
  · intro hs
    apply sub_nonpos.mp
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos hA hs

private theorem graftKleinCorner_mem_closedDisk (B : SL(2, ℝ)) (i : Fin 3) :
    graftKleinCorner B i ∈ closedBall (0 : ℂ) 1 :=
  kleinAction_maps_closedDisk _ (by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le)

private theorem fold_apex_zero (g : GraftedData) (v : GraftVertex g) (hv : graftLeaf g v)
    (B : SL(2, ℝ)) : graftOriginKleinPlane g v B (graftKleinCorner B 2) = 0 := by
  classical
  rw [graftOriginKleinPlane_eval,graftOriginKleinWeight]
  simp [hv]

private theorem graftKleinOrdinary_plane_order (d : FiniteForestSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hP : ValidCode (patchCode (finiteGraftedData d)))
    (hC : ∀ p, ValidCode ((finiteGraftedData d).children p))
    {v w : GraftVertex (finiteGraftedData d)} {j k : Fin 3}
    (h : graftPaired (finiteGraftedData d) v j w k)
    (e : Deck (canonicalGraftGroup (finiteGraftedData d))) (q : ℂ) :
    let g := finiteGraftedData d
    let X := graftKleinAtlasCorner g (v, e)
    let P := graftOriginAtlasPlane g (v, e)
    let Q := graftOriginAtlasPlane g (w,e)
    (0 ≤ orient (X j) (X (j+1)) q → P q ≤ Q q) ∧
      (orient (X j) (X (j+1)) q ≤ 0 → Q q ≤ P q) := by
  intro g X P Q
  let B := graftKleinChart g (v, e)
  let C := graftKleinChart g (w,e)
  let Y := graftKleinAtlasCorner g (w,e)
  let r₁ := X (j+2)
  let r₂ := Y (k+2)
  let s := orient (X j) (X (j+1))
  have hGeo := graftKleinAtlas_pair_corners g h e
  have hFirst : 0 < s r₁ := hGeo.2.2.1
  have hSecond : s r₂ < 0 := hGeo.2.2.2
  have hA (hh : P r₁ ≤ Q r₁) : (0 ≤ s q → P q ≤ Q q) ∧ (s q ≤ 0 → Q q ≤ P q) :=
    plane_weak_order (div_nonneg (sub_nonneg.mpr hh) hFirst.le)
      (graftKleinAtlas_pair_plane_difference g hP hC h e r₁ q hFirst.ne')
  have hB (hh : Q r₂ ≤ P r₂) : (0 ≤ s q → P q ≤ Q q) ∧ (s q ≤ 0 → Q q ≤ P q) :=
    plane_weak_order (div_nonneg_of_nonpos (sub_nonpos.mpr hh) hSecond.le)
      (graftKleinAtlas_pair_plane_difference g hP hC h e r₂ q hSecond.ne)
  cases hV : graftAngles g v with
  | none =>
    have hLeafV := (graftLeaf_iff_angles_none g v).mpr hV
    have hj := graftLeaf_paired_side_zero g hLeafV h
    have hZero : P r₁ = 0 := by
      change graftOriginKleinPlane g v B (graftKleinCorner B (j+2)) = 0
      rw [hj,zero_add]
      exact fold_apex_zero g v hLeafV B
    apply hA
    rw [hZero]
    cases hW : graftAngles g w with
    | none =>
      have hLeafW := (graftLeaf_iff_angles_none g w).mpr hW
      have hk := graftLeaf_paired_side_zero g hLeafW (graftPaired_symm g v w j k h)
      have hNe : r₁ ≠ graftKleinCorner C 2 := by
        have he : graftKleinCorner C 2 = r₂ := by
          change graftKleinCorner C 2 = graftKleinCorner C (k+2)
          rw [hk,zero_add]
        rw [he]
        exact fun hh => (hFirst.trans (hh.symm ▸ hSecond)).false
      exact (graftOriginKleinPlane_folded_pos g hP hC w hLeafW C r₁
        (graftKleinCorner_mem_closedDisk B _) hNe).le
    | some ef =>
      obtain ⟨y,_,_,hh,hSupport⟩ := graftOriginKleinPlane_cubic g hP hC w ef hW C
      change 0 ≤ graftOriginKleinPlane g w C r₁
      rw [hSupport]
      exact (originKleinSupportPlane_pos _ hh _ (by
        simpa only [mem_closedBall,dist_zero_right] using graftKleinCorner_mem_closedDisk B (j+2))).le
  | some ab =>
    cases hW : graftAngles g w with
    | none =>
      have hLeafW := (graftLeaf_iff_angles_none g w).mpr hW
      have hk := graftLeaf_paired_side_zero g hLeafW (graftPaired_symm g v w j k h)
      have hZero : Q r₂ = 0 := by
        change graftOriginKleinPlane g w C (graftKleinCorner C (k+2)) = 0
        rw [hk,zero_add]
        exact fold_apex_zero g w hLeafW C
      apply hB
      rw [hZero]
      obtain ⟨y,_,_,hh,hSupport⟩ := graftOriginKleinPlane_cubic g hP hC v ab hV B
      change 0 ≤ graftOriginKleinPlane g v B r₂
      rw [hSupport]
      exact (originKleinSupportPlane_pos _ hh _ (by
        simpa only [mem_closedBall,dist_zero_right] using graftKleinCorner_mem_closedDisk C (k+2))).le
    | some ef =>
      have hStrict := finiteGraft_cubic_angle_sum_lt d hb hc h ab ef hV hW
      exact hA (graftKleinCubicPair_third_strict g hP hC h e ab ef hV hW hStrict).le

private theorem foldedKlein_corner_period (g : GraftedData) (v : GraftVertex g)
    (d e : Deck (canonicalGraftGroup g)) (n : ℤ)
    (h : (QuotientGroup.mk (graftKleinChart g (v, e)) : PSL2) =
      QuotientGroup.mk (graftKleinChart g (v, d) * leafTranslationSL ^ n)) (j : Fin 3) :
    graftKleinAtlasCorner g (v, e) j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (graftKleinChart g (v, d)))
        (kleinAction ((Matrix.SpecialLinearGroup.mapGL ℝ leafTranslationSL)^n)
          (triangleKleinCorner j)) := by
  have hq : triangleKleinCorner j ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
  change graftKleinCorner (graftKleinChart g (v, e)) j = _
  rw [graftKleinCorner_eq_of_mk _ _ h, graftKleinCorner,slKleinAction_mul_closed _ _ hq,map_zpow]

private theorem graftKleinFold_neighbor (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v)
    (d : Deck (canonicalGraftGroup g)) (j : Fin 3) (hj : j ≠ 0) :
    ∃ (b : GraftAtlasTileIndex g) (k : Fin 3),
      graftKleinAtlasCorner g (v, d) j = graftKleinAtlasCorner g b (k+1) ∧
      graftKleinAtlasCorner g (v, d) (j+1) = graftKleinAtlasCorner g b k ∧
      EqOn (graftOriginAtlasPlane g (v, d)) (graftOriginAtlasPlane g b) (ball (0 : ℂ) 1) := by
  let T := Matrix.SpecialLinearGroup.mapGL ℝ leafTranslationSL
  have hR₀ : kleinAction T (triangleKleinCorner 0) = triangleKleinCorner 1 :=
    actual_fold_translation_klein_corner_images.1
  have hR₂ : kleinAction T (triangleKleinCorner 2) = triangleKleinCorner 2 :=
    actual_fold_translation_klein_corner_images.2
  have hq (i : Fin 3) : triangleKleinCorner i ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le
  have hI₁ : kleinAction T⁻¹ (triangleKleinCorner 1) = triangleKleinCorner 0 := by
    rw [←hR₀,kleinAction_inv_closedDisk _ (hq 0)]
  have hI₂ : kleinAction T⁻¹ (triangleKleinCorner 2) = triangleKleinCorner 2 := by
    conv_lhs => rw [←hR₂]
    exact kleinAction_inv_closedDisk T (hq 2)
  have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with rfl | rfl
  · obtain ⟨e,he⟩ := graftKleinLeaf_neighbor_period g v hv d 1
    refine ⟨(v, e),2,?_ ,?_ ,graftOriginKleinPlane_fold_period g hP hC v hv _ _ 1 he⟩
    · change graftKleinAtlasCorner g (v, d) 1 = graftKleinAtlasCorner g (v, e) 0
      rw [foldedKlein_corner_period g v d e 1 he 0,zpow_one,hR₀]
      rfl
    · change graftKleinAtlasCorner g (v, d) 2 = graftKleinAtlasCorner g (v, e) 2
      rw [foldedKlein_corner_period g v d e 1 he 2,zpow_one,hR₂]
      rfl
  · obtain ⟨e,he⟩ := graftKleinLeaf_neighbor_period g v hv d (-1)
    refine ⟨(v, e),1,?_ ,?_ ,graftOriginKleinPlane_fold_period g hP hC v hv _ _ (-1) he⟩
    · change graftKleinAtlasCorner g (v, d) 2 = graftKleinAtlasCorner g (v, e) 2
      rw [foldedKlein_corner_period g v d e (-1) he 2,zpow_neg,zpow_one,hI₂]
      rfl
    · change graftKleinAtlasCorner g (v, d) 0 = graftKleinAtlasCorner g (v, e) 1
      rw [foldedKlein_corner_period g v d e (-1) he 1,zpow_neg,zpow_one,hI₁]
      rfl

/-- All genuine sides of an original finite graft satisfy the concave
seam comparison, including vertical partners named by the actual deck. -/
theorem finiteGraft_origin_side_order (d : FiniteForestSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hP : ValidCode (patchCode (finiteGraftedData d)))
    (hC : ∀ p, ValidCode ((finiteGraftedData d).children p)) :
    GraftOriginSideOrder (finiteGraftedData d) := by
  rintro ⟨v,e⟩ j
  let g := finiteGraftedData d
  rcases graftSide_paired_or_fold g v j with ⟨w,k,h⟩ | ⟨hv,hj⟩
  · have hCorners := graftKleinAtlas_pair_corners g h e
    exact ⟨(w,e),k,hCorners.1,hCorners.2.1,fun q _ =>
      graftKleinOrdinary_plane_order d hb hc hP hC h e q⟩
  · obtain ⟨b,k,h₀,h₁,he⟩ := graftKleinFold_neighbor g hP hC v hv e j hj
    exact ⟨b,k,h₀,h₁,fun q hq => ⟨fun _ => (he hq).le,fun _ => (he hq).ge⟩⟩

end WP.V5.Brownian.BC.GraftDeterministic
