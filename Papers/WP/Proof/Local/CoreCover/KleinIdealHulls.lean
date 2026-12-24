import Papers.WP.Proof.Local.ClusterHulls.PlaneSeparation
import Papers.WP.Proof.Local.CoreCover.CoreHull
import Papers.WP.Proof.Geometry.ClosedDiskKleinOrientation
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Mathlib.Analysis.Convex.Caratheodory

/-! The Klein image of a closed hull of complete hyperbolic lines is the
intersection of the open disk with the Euclidean hull of its ideal ends. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.ClusterHulls WP.External.ShortSupportingPieceGeometry

private theorem axisKlein_in_segment {p : ℍ} (hp : p ∈ range Axial.axis) :
    klein p ∈ segment ℝ (-Complex.I) Complex.I := by
  let k := klein p
  have hRe : k.re = 0 := by
    have hp0 := (Axial.Uniqueness.mem_range_axis_iff p).mp hp
    change 2 * p.re / kleinDenom p = 0
    rw [hp0,mul_zero,zero_div]
  have hi := Complex.abs_im_le_norm k
  have hn : ‖k‖ < 1 := klein_norm_lt_one p
  have hIm : -1 < k.im ∧ k.im < 1 := abs_lt.mp (hi.trans_lt hn)
  rw [segment_eq_image_lineMap]
  refine ⟨(k.im+1)/2,⟨by linarith only [hIm.1],by linarith only [hIm.2]⟩,?_⟩
  rw [AffineMap.lineMap_apply_module]
  change _ = k
  apply Complex.ext
  · simp [Complex.add_re,hRe]
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.neg_im,Complex.I_im]
    ring

private theorem axisKlein_open_segment_subset :
    openSegment ℝ (-Complex.I) Complex.I ⊆ klein '' range Axial.axis := by
  intro k hk
  rw [openSegment_eq_image_lineMap] at hk
  obtain ⟨t,ht,rfl⟩ := hk
  have he : AffineMap.lineMap (-Complex.I) Complex.I t = (2*t-1) • Complex.I := by
    rw [AffineMap.lineMap_apply_module]
    apply Complex.ext
    · simp [Complex.add_re]
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.neg_im,Complex.I_im]
      ring
  rw [he]
  have hNorm : ‖(2*t-1) • Complex.I‖ < 1 := by
    rw [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hBall : (2*t-1) • Complex.I ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball,dist_zero_right]
  let p := kleinHomeomorph.symm ⟨_,hBall⟩
  have hp : klein p = (2*t-1) • Complex.I :=
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨_,hBall⟩)
  have hReal : (klein p).re = 0 := by rw [hp, Complex.smul_re,Complex.I_re,smul_zero]
  have hPr : p.re = 0 := by
    change 2 * p.re / kleinDenom p = 0 at hReal
    have hh := (div_eq_zero_iff.mp hReal).resolve_right (kleinDenom_pos p).ne'
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact ⟨p,(Axial.Uniqueness.mem_range_axis_iff p).mpr hPr,hp⟩

private theorem axisKlein_endpoints :
    (-Complex.I) ∈ closure (klein '' range Axial.axis) ∧
      Complex.I ∈ closure (klein '' range Axial.axis) := by
  apply And.intro <;> apply closure_mono axisKlein_open_segment_subset <;>
    apply segment_subset_closure_openSegment
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

/-- Each genuine complete geodesic has both ideal ends in its physical
Klein closure. Its whole finite image lies on the segment between them. -/
theorem complete_line_in_ideal_segment {L : Set ℍ} (hL : IsLine L) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧
      a ∈ closure (klein '' L) ∧ b ∈ closure (klein '' L) ∧
      klein '' L ⊆ segment ℝ a b := by
  obtain ⟨l,hl,he⟩ := hL
  obtain ⟨P,hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range l hl
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  let F := kleinAction g
  let a := F (-Complex.I)
  let b := F Complex.I
  have hzI : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hImg : klein '' L = F '' (klein '' range Axial.axis) := by
    rw [← he,hP,Set.image_image]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨Axial.axis t,mem_range_self t,by
        dsimp only [Function.comp_apply,F,g,Axial.conjugateAxis]
        rw [kleinAction_klein]
        rfl⟩
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨Axial.conjugateAxis P t,mem_range_self t,?_⟩
      dsimp only [Function.comp_apply,F,g,Axial.conjugateAxis]
      rw [kleinAction_klein]
      rfl
  have hInjective : Set.InjOn F (closedBall (0 : ℂ) 1) := by
    intro x hx y hy he'
    have hx' := kleinAction_inv_closedDisk g hx
    have hy' := kleinAction_inv_closedDisk g hy
    simpa only [F,he',hy'] using hx'.symm
  have hne : a ≠ b := fun h => by
    have hi := congrArg Complex.im (hInjective hzI hI h)
    norm_num at hi
  have hIn : klein '' range Axial.axis ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z,_,rfl⟩
    exact ball_subset_closedBall (by simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z)
  have hcl (z : ℂ) (hzb : z ∈ closedBall (0 : ℂ) 1)
      (hz : z ∈ closure (klein '' range Axial.axis)) : F z ∈ closure (klein '' L) := by
    rw [hImg]
    exact ((continuousOn_kleinAction_closedDisk g z hzb).mono hIn).mem_closure_image hz
  have hSeg : F '' (segment ℝ (-Complex.I) Complex.I) = segment ℝ a b :=
    kleinAction_image_segment_closed g _ _ (by simp) (by simp)
  refine ⟨a,b,(kleinAction_norm_one_iff g (by norm_num)).mpr (by simp),
    (kleinAction_norm_one_iff g (by norm_num)).mpr (by simp),hne,
    hcl _ hzI axisKlein_endpoints.1,hcl _ hI axisKlein_endpoints.2,?_⟩
  rw [hImg,← hSeg]
  apply image_mono
  rintro _ ⟨z,hz,rfl⟩
  exact axisKlein_in_segment hz

/-- The ideal points determined by the same actual family of complete
geodesics. This uses a frontier in the plane of the closed Klein disk. -/
def kleinIdealEndpoints (W : Set ℍ) : Set ℂ :=
  closure (klein '' W) ∩ sphere (0 : ℂ) 1

theorem kleinIdealEndpoints_compact (W : Set ℍ) : IsCompact (kleinIdealEndpoints W) :=
  (isCompact_sphere (0 : ℂ) 1).inter_left isClosed_closure

theorem klein_image_univ : klein '' (univ : Set ℍ) = ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z,_,rfl⟩
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
  · intro hw
    exact ⟨kleinHomeomorph.symm ⟨w,hw⟩,mem_univ _,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w,hw⟩)⟩


/-- The closed Euclidean convex hull of the true ideal ends in the model
circle. It is compact, including for an infinite line union. -/
def closedIdealHull (W : Set ℍ) : Set ℂ :=
  closure (convexHull ℝ (kleinIdealEndpoints W))

theorem closedIdealHull_isCompact (W : Set ℍ) : IsCompact (closedIdealHull W) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  exact inter_subset_right.trans sphere_subset_closedBall

/-- The closed intrinsic convex hull of a union of genuine complete lines
coincides with the actual open-disk part of its ideal hull. -/
theorem klein_closedGeodesicHull_eq_ideal (W : Set ℍ)
    (hLine : ∀ z ∈ W, ∃ L, IsLine L ∧ z ∈ L ∧ L ⊆ W) :
    klein '' closedGeodesicHull W = closedIdealHull W ∩ ball (0 : ℂ) 1 := by
  let H := closedGeodesicHull W
  let K := closedIdealHull W
  have hK : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hHclosed : IsClosed H := isClosed_sInter (fun _ h => h.1)
  have hHconv : geodesicallyConvex H := by
    intro a ha s t hs ht r hr
    apply mem_sInter.mpr
    intro D hD
    exact hD.2.1 a ha s t (mem_sInter.mp hs D hD) (mem_sInter.mp ht D hD) r hr
  let D := klein ⁻¹' K
  have hImg : klein '' D = K ∩ ball (0 : ℂ) 1 := by
    rw [show D = klein ⁻¹' K from rfl,image_preimage_eq_inter_range,← image_univ,klein_image_univ]
  have hDi : GeodesicallyConvex D := by
    apply geodesicallyConvex_of_klein_convex
    rw [hImg]
    exact hK.inter (convex_ball _ _)
  have hWD : W ⊆ D := by
    intro x hx
    obtain ⟨L,hL,hXL,hLW⟩ := hLine x hx
    obtain ⟨a,b,ha,hb,_,hAcl,hBcl,hSeg⟩ := complete_line_in_ideal_segment hL
    have ha' : a ∈ kleinIdealEndpoints W :=
      ⟨closure_mono (image_mono hLW) hAcl,by simpa [mem_sphere,dist_zero_right] using ha⟩
    have hb' : b ∈ kleinIdealEndpoints W :=
      ⟨closure_mono (image_mono hLW) hBcl,by simpa [mem_sphere,dist_zero_right] using hb⟩
    change klein x ∈ K
    exact subset_closure ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha')
      (subset_convexHull ℝ _ hb') (hSeg (mem_image_of_mem _ hXL)))
  apply Subset.antisymm
  · rw [← hImg]
    exact image_mono (hull_minimal W D (isClosed_closure.preimage continuous_klein) hDi hWD)
  · rintro x ⟨hx,hBall⟩
    have hEnds : kleinIdealEndpoints W ⊆ closure (klein '' H) :=
      inter_subset_left.trans (closure_mono (image_mono (hull_contains W)))
    have hContain : K ⊆ closure (klein '' H) := by
      apply closure_minimal _ isClosed_closure
      exact convexHull_min hEnds (convex_klein_image H hHconv).closure
    let z := kleinHomeomorph.symm ⟨x,hBall⟩
    have he : klein z = x := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨x,hBall⟩)
    have hz : z ∈ klein ⁻¹' closure (klein '' H) := by
      change klein z ∈ closure (klein '' H)
      rw [he]
      exact hContain hx
    rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
      Set.preimage_image_eq _ klein_injective,hHclosed.closure_eq] at hz
    exact ⟨z,hz,he⟩

/-- Every ideal point of a union of actual lines is a limit of individual
line endpoints. The exposed affine direction of a circle point controls
both endpoints of any chord approaching it. -/
theorem klein_ideal_ends_union_lines_eq_closure_individual
    {ι : Type*} (L : ι → Set ℍ) (hL : ∀ i, IsLine (L i)) :
    kleinIdealEndpoints (⋃ i, L i) = closure (⋃ i, kleinIdealEndpoints (L i)) := by
  let E := ⋃ i, kleinIdealEndpoints (L i)
  have hClosed : IsClosed (kleinIdealEndpoints (⋃ i, L i)) :=
    (kleinIdealEndpoints_compact _).isClosed
  have hSub : E ⊆ kleinIdealEndpoints (⋃ i, L i) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact ⟨closure_mono (image_mono (subset_iUnion L i)) hi.1, hi.2⟩
  apply Subset.antisymm _ (closure_minimal hSub hClosed)
  intro z hz
  have hzN : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
  rw [Metric.mem_closure_iff]
  intro ε hε
  let f : ℂ →L[ℝ] ℝ := z.re • Complex.reCLM + z.im • Complex.imCLM
  have hF (p : ℂ) : f p = z.re * p.re + z.im * p.im := by
    simp only [f, add_apply, smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hSelf : f z = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hzN
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
    rw [hF]
    exact h
  let b := 1 - ε ^ 2 / 2
  have hb : b < f z := by
    rw [hSelf]
    dsimp [b]
    nlinarith only [sq_pos_of_pos hε]
  have hNear : {p | b < f p} ∈ 𝓝 z :=
    (isOpen_lt continuous_const f.continuous).mem_nhds hb
  obtain ⟨p, hp, ⟨w, hw, rfl⟩⟩ := mem_closure_iff_nhds.mp hz.1 _ hNear
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  obtain ⟨a, c, ha, hc, _, haL, hcL, hSeg⟩ := complete_line_in_ideal_segment (hL i)
  have haE : a ∈ E := mem_iUnion.mpr ⟨i, haL, by simpa only [mem_sphere, dist_zero_right] using ha⟩
  have hcE : c ∈ E := mem_iUnion.mpr ⟨i, hcL, by simpa only [mem_sphere, dist_zero_right] using hc⟩
  have hEndpoint (u : ℂ) (hu : ‖u‖ = 1) (hd : ε ≤ dist z u) : f u ≤ b := by
    have hzSq := congrArg (fun r : ℝ => r ^ 2) hzN
    have huSq := congrArg (fun r : ℝ => r ^ 2) hu
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hzSq huSq
    have hD := pow_le_pow_left₀ hε.le hd 2
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im] at hD
    rw [hF]
    change z.re * u.re + z.im * u.im ≤ 1 - ε ^ 2 / 2
    nlinarith only [hzSq, huSq, hD]
  by_contra! hNo
  have hfa := hEndpoint a ha (hNo a haE)
  have hfc := hEndpoint c hc (hNo c hcE)
  have hAffine : Convex ℝ {z | f z ≤ b} :=
    (convex_Iic b).linear_preimage f.toLinearMap
  have hfw := hAffine.segment_subset hfa hfc (hSeg (mem_image_of_mem _ hi))
  have hle : f (klein w) ≤ b := hfw
  have hlt : b < f (klein w) := hp
  exact (not_lt_of_ge hle) hlt

/-- On the ideal circle a closed hull has exactly the original ideal
endpoints. A missing endpoint is strictly separated by its exposed radial
linear functional. -/
theorem closedIdealHull_inter_sphere_eq_ideal (W : Set ℍ) :
    closedIdealHull W ∩ sphere (0 : ℂ) 1 = kleinIdealEndpoints W := by
  let E := kleinIdealEndpoints W
  have hSub : E ⊆ closedIdealHull W ∩ sphere (0 : ℂ) 1 :=
    fun _ hp => ⟨subset_closure (subset_convexHull ℝ _ hp), hp.2⟩
  apply Subset.antisymm _ hSub
  intro z hz
  by_contra hZ
  have hzNorm : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
  let f : ℂ →L[ℝ] ℝ := z.re • Complex.reCLM + z.im • Complex.imCLM
  have hF (p : ℂ) : f p = z.re * p.re + z.im * p.im := by
    simp only [f, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hzSq := congrArg (fun r : ℝ => r ^ 2) hzNorm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hzSq
  have hzF : f z = 1 := by rw [hF]; exact hzSq
  have hE : E.Nonempty := by
    by_contra h
    have he : E = ∅ := not_nonempty_iff_eq_empty.mp h
    have hHull : z ∈ closure (convexHull ℝ E) := hz.1
    simp [he] at hHull
  obtain ⟨p, hp, hMax⟩ := (kleinIdealEndpoints_compact W).exists_isMaxOn hE f.continuous.continuousOn
  have hpN : ‖p‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hD : 0 < dist z p ^ 2 := sq_pos_of_pos (dist_pos.mpr (fun h => hZ (h.symm ▸ hp)))
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im] at hD
  have hpSq := congrArg (fun r : ℝ => r ^ 2) hpN
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hpSq
  have hpF : f p < 1 := by rw [hF]; nlinarith only [hzSq, hpSq, hD]
  have hIn : closedIdealHull W ⊆ {w | f w ≤ f p} := by
    apply closure_minimal _ (isClosed_le f.continuous continuous_const)
    exact convexHull_min (fun _ h => hMax h) ((convex_Iic (f p)).linear_preimage f.toLinearMap)
  have hle : f z ≤ f p := hIn hz.1
  rw [hzF] at hle
  exact hpF.not_ge hle

/-- The ideal endpoints of the actual line in an explicit frame. -/
theorem kleinIdealEndpoints_conjugateAxis (P : SL(2, ℝ)) :
    kleinIdealEndpoints (range (Axial.conjugateAxis P)) =
      {kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) (-Complex.I), kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I} := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  let F := kleinAction g
  let a := F (-Complex.I)
  let b := F Complex.I
  have ha : ‖a‖ = 1 := (kleinAction_norm_one_iff g (by norm_num)).mpr (by simp)
  have hb : ‖b‖ = 1 := (kleinAction_norm_one_iff g (by norm_num)).mpr (by simp)
  have hImg : klein '' range (Axial.conjugateAxis P) = F '' (klein '' range Axial.axis) := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨Axial.axis t, mem_range_self t, by
        dsimp only [Function.comp_apply, F, g, Axial.conjugateAxis]
        rw [kleinAction_klein]
        rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨Axial.conjugateAxis P t, mem_range_self t, ?_⟩
      dsimp only [Function.comp_apply, F, g, Axial.conjugateAxis]
      rw [kleinAction_klein]
      rfl
  have hIn : klein '' range Axial.axis ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    exact ball_subset_closedBall (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z)
  have hCl : F '' closure (klein '' range Axial.axis) = closure (klein '' range (Axial.conjugateAxis P)) :=
    (kleinAction_image_closure g (klein '' range Axial.axis) hIn).trans (congrArg closure hImg.symm)
  have hAxes : klein '' range (Axial.conjugateAxis P) ⊆ segment ℝ a b := by
    rw [hImg, ← kleinAction_image_segment_closed g _ _ (by simp) (by simp)]
    apply image_mono
    rintro _ ⟨z, hz, rfl⟩
    exact axisKlein_in_segment hz
  have hSeg : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hAxesCl := closure_minimal hAxes hSeg
  have haCl : a ∈ closure (klein '' range (Axial.conjugateAxis P)) :=
    hCl ▸ mem_image_of_mem F axisKlein_endpoints.1
  have hbCl : b ∈ closure (klein '' range (Axial.conjugateAxis P)) :=
    hCl ▸ mem_image_of_mem F axisKlein_endpoints.2
  have hab : a ≠ b := fun h => by
    have he := kleinAction_injOn_closedDisk g (by simp) (by simp) h
    have hi := congrArg Complex.im he
    norm_num at hi
  ext z
  constructor
  · intro hz
    have hzN : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
    have hzAB := hAxesCl hz.1
    rw [segment_eq_image_lineMap] at hzAB
    obtain ⟨t, ht, rfl⟩ := hzAB
    rcases eq_or_lt_of_le ht.1 with he | hLeft
    · simp [← he, a, b, F, g]
    rcases eq_or_lt_of_le ht.2 with he | hRight
    · simp [he, a, b, F, g]
    have hzInner : AffineMap.lineMap a b t ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨hLeft, hRight⟩
    have h := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
      (by simpa only [mem_closedBall, dist_zero_right] using ha.le)
      (by simpa only [mem_closedBall, dist_zero_right] using hb.le) hab hzInner
    rw [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0), mem_ball, dist_zero_right, hzN] at h
    exact (lt_irrefl _ h).elim
  · intro hz
    change z ∈ ({a, b} : Set ℂ) at hz
    rcases mem_insert_iff.mp hz with rfl | h
    · exact ⟨haCl, by simpa only [mem_sphere, dist_zero_right] using ha⟩
    · rcases mem_singleton_iff.mp h with rfl
      exact ⟨hbCl, by simpa only [mem_sphere, dist_zero_right] using hb⟩

end WP.V5.Local.CoreCover
