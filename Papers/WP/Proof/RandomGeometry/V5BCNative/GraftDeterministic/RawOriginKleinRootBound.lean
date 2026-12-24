import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinPlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginStarClosure

/-! At the original marked chart a common supporting plane for the
decorated finite atlases gives a uniform bound for all true origin sites. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut HeadBlob RootForestGeometry CanonicalGraftAtlas StarPrefixCarrier
open DecorationPath CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

theorem graftOriginKleinPlane_continuous (g : GraftedData) (v : GraftVertex g) (B : SL(2, ℝ)) :
    Continuous (graftOriginKleinPlane g v B) :=
  kleinTrianglePlane_continuous _ _ _ _ _ _

/-- The known root tile plane controls the translated sites in all finite
completions as soon as that plane supports their exact decorated roofs. -/
theorem exists_uniformOriginSiteLowerBound_of_support (d : InfiniteStarSeed)
    (hP : ∀ h, ValidCode (patchCode (completionGraftedData d h)))
    (hC : ∀ h p, ValidCode ((completionGraftedData d h).children p))
    (hSupport : ∀ h (a : GraftOriginSite (completionGraftedData d h)) (B : SL(2, ℝ)),
      (QuotientGroup.mk B : PSL2) =
        (a.2 : PSL2) * (canonicalGraftAtlas (completionGraftedData d h)).chart a.1.val.1 →
      graftOriginKleinWeight (completionGraftedData d h) a.1.val.1 B a.1.val.2 ≤
        graftOriginKleinPlane (completionGraftedData d h) (.inl d.2.1.2.1) 1
          (graftKleinCorner B a.1.val.2)) :
    ∃ C : ℝ, UniformOriginSiteLowerBound d C := by
  let P := graftOriginKleinPlane (completionGraftedData d 0) (.inl d.2.1.2.1) 1
  let z := d.2.1.2.2.2.val
  have hFixed (h : ℕ) : graftOriginKleinPlane (completionGraftedData d h)
      (.inl d.2.1.2.1) 1 = P := by
    have hLam (i : Fin 3) : graftLambdas (completionGraftedData d h) (.inl d.2.1.2.1) i =
        graftLambdas (completionGraftedData d 0) (.inl d.2.1.2.1) i := rfl
    have hFold : graftLeaf (completionGraftedData d h) (.inl d.2.1.2.1) ↔
        graftLeaf (completionGraftedData d 0) (.inl d.2.1.2.1) := Iff.rfl
    have hWeight (i : Fin 3) : graftOriginKleinWeight (completionGraftedData d h)
        (.inl d.2.1.2.1) 1 i =
          graftOriginKleinWeight (completionGraftedData d 0) (.inl d.2.1.2.1) 1 i := by
      classical
      unfold graftOriginKleinWeight
      simp only [hFold]
      have hL : graftLambdas (completionGraftedData d h) (.inl d.2.1.2.1) =
          graftLambdas (completionGraftedData d 0) (.inl d.2.1.2.1) := funext hLam
      rw [hL]
    unfold graftOriginKleinPlane P
    simp only [hWeight]
    rfl
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ) 1).image
    (graftOriginKleinPlane_continuous (completionGraftedData d 0) (.inl d.2.1.2.1) 1) |>.bddAbove
  let K := (kleinDenom z / z.im)*(1-‖klein z‖)
  let H := K/(max 1 M)
  have hK : 0 < K := mul_pos (div_pos (kleinDenom_pos z) z.im_pos)
    (sub_pos.mpr (klein_norm_lt_one z))
  have hM' : 0 < max 1 M := zero_lt_one.trans_le (le_max_left 1 M)
  have hH : 0 < H := div_pos hK hM'
  have hPlane (q : ℂ) (hq : q ∈ closedBall (0 : ℂ) 1) :
      P q ≤ originKleinSupportPlane z H q := by
    have hq' : ‖q‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hq
    have hNorm : (klein z * star q).re ≤ ‖klein z‖ := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,Complex.star_def,Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) hq'
    have hA : K ≤ (kleinDenom z / z.im)*(1-(klein z * star q).re) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hNorm 1) (div_nonneg (kleinDenom_pos z).le z.im_pos.le)
    have hB : max 1 M = K/H := by dsimp only [H]; field_simp [hK.ne',hM'.ne']
    apply (hM (mem_image_of_mem P hq)).trans
    exact (le_max_right 1 M).trans (hB.le.trans (div_le_div_of_nonneg_right hA hH.le))
  refine ⟨Real.log H,?_⟩
  intro h a
  let g := completionGraftedData d h
  let v := a.1.val.1
  let i := a.1.val.2
  let A := (a.2 : PSL2) * (canonicalGraftAtlas g).chart v
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective A
  have hq : graftKleinCorner B i ∈ closedBall (0 : ℂ) 1 := kleinAction_maps_closedDisk _
    (by simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le)
  have hDom : graftOriginKleinWeight g v B i ≤ originKleinSupportPlane z H (graftKleinCorner B i) :=
    (hSupport h a B hB).trans (by
      rw [hFixed]
      exact hPlane (graftKleinCorner B i) hq)
  rw [graftOriginKleinCorner_plane_value g (hP h) (hC h) v B i a.1.property z H] at hDom
  have hWeight : 0 < graftOriginKleinWeight g v B i := by
    classical
    have hi : ¬(i = 2 ∧ graftLeaf g v) := by
      rintro ⟨h₁,h₂⟩
      exact a.1.property.elim (fun h => h h₁) (fun h => h h₂)
    unfold graftOriginKleinWeight
    rw [ite_eq_right hi]
    exact div_pos (originKleinDecoration_pos _)
      (cubicOriginHeight_positive (graftLambdas_positive g (hP h) (hC h) v) i)
  have hFactor : 1 ≤ graftCornerInverseHeight g v i (B⁻¹ • z)/H :=
    (mul_le_mul_iff_of_pos_left hWeight).mp (by
      simpa only [mul_one] using hDom)
  have hRecip : H ≤ graftCornerInverseHeight g v i (B⁻¹ • z) :=
    by simpa only [one_mul] using (le_div_iff₀ hH).mp hFactor
  have he : (B⁻¹ • z) = ((canonicalGraftAtlas g).chart v)⁻¹ • (((a.2⁻¹ : Deck _) : PSL2) • z) := by
    rw [←mk_smul,QuotientGroup.mk_inv,hB,show A = (a.2 : PSL2) *
      (canonicalGraftAtlas g).chart v from rfl,mul_inv_rev,mul_smul,Subgroup.coe_inv]
  have hRoot : (canonicalGraftAtlas g).chart (.inl d.2.1.2.1) • z = z := by
    rw [show (canonicalGraftAtlas g).chart (.inl d.2.1.2.1) = 1 from
      (canonicalGraftAtlas g).root_chart,one_smul]
  rw [hRoot,graftOriginSiteLog]
  exact Real.log_le_log hH (he ▸ hRecip)

end WP.V5.Brownian.BC.GraftDeterministic
