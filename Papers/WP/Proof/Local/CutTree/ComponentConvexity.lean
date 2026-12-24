import Papers.WP.Proof.Local.CutTree.WallChambers
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! In the genuine Klein chart a cut chamber is exactly the intersection
of the open sides containing any one of its original points. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane Classical

namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

private def chosenOpenSide (L : LiftedWall Gamma cut) (x : ℍ) : Set ℂ :=
  if 0 < wallValue Gamma cut L x then {w | 0 < wallAffine Gamma cut L w}
    else {w | wallAffine Gamma cut L w < 0}

private theorem convex_chosenOpenSide (L : LiftedWall Gamma cut) (x : ℍ) :
    Convex ℝ (chosenOpenSide Gamma cut L x) := by
  unfold chosenOpenSide
  split
  · exact (convex_Ioi (0 : ℝ)).affine_preimage (wallAffine Gamma cut L).toAffineMap
  · exact (convex_Iio (0 : ℝ)).affine_preimage (wallAffine Gamma cut L).toAffineMap

private theorem mem_chosenOpenSide_iff (L : LiftedWall Gamma cut) (x y : ℍ) :
    klein y ∈ chosenOpenSide Gamma cut L x ↔
      (0 < wallValue Gamma cut L y ↔ 0 < wallValue Gamma cut L x) ∧
        wallValue Gamma cut L y ≠ 0 := by
  unfold chosenOpenSide
  split_ifs with hx
  · change 0 < wallValue Gamma cut L y ↔ _
    exact ⟨fun h => ⟨iff_of_true h hx,h.ne'⟩,fun h => h.1.mpr hx⟩
  · change wallValue Gamma cut L y < 0 ↔ _
    exact ⟨fun h => ⟨iff_of_false h.not_gt hx,h.ne⟩,
      fun h => lt_of_le_of_ne (le_of_not_gt (h.1.not.mpr hx)) h.2⟩

theorem componentRegion_klein_image (c : Vertex Gamma cut)
    {x : ℍ} (hx : x ∈ componentRegion Gamma cut c) :
    klein '' componentRegion Gamma cut c =
      ball (0 : ℂ) 1 ∩ ⋂ L, chosenOpenSide Gamma cut L x := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨by simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z,mem_iInter.mpr ?_⟩
    intro L
    exact (mem_chosenOpenSide_iff Gamma cut L x z).mpr
      ⟨same_wall_sign_of_component Gamma cut L c hz hx,
       (mem_cutOpen_iff_wallValue Gamma cut z).mp hz.1 L⟩
  · intro w hw
    let y := kleinHomeomorph.symm ⟨w,hw.1⟩
    have hk : klein y = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w,hw.1⟩)
    have hSign (L : LiftedWall Gamma cut) :
        (0 < wallValue Gamma cut L y ↔ 0 < wallValue Gamma cut L x) ∧
          wallValue Gamma cut L y ≠ 0 := by
      apply (mem_chosenOpenSide_iff Gamma cut L x y).mp
      rw [hk]
      exact mem_iInter.mp hw.2 L
    have hy : y ∈ cutOpen Gamma cut :=
      (mem_cutOpen_iff_wallValue Gamma cut y).mpr fun L => (hSign L).2
    let yC : CutPoint Gamma cut := ⟨y,hy⟩
    let xC : CutPoint Gamma cut := ⟨x,hx.1⟩
    have he := component_eq_of_wallSigns Gamma cut yC xC (fun L => (hSign L).1)
    exact ⟨y,⟨hy,he.trans hx.2⟩,hk⟩

theorem componentRegion_klein_convex (c : Vertex Gamma cut) :
    Convex ℝ (klein '' componentRegion Gamma cut c) := by
  obtain ⟨x,hx⟩ := componentRegion_nonempty Gamma cut c
  rw [componentRegion_klein_image Gamma cut c hx]
  exact (convex_ball _ _).inter (convex_iInter (convex_chosenOpenSide Gamma cut · x))

theorem closure_component_klein_convex (c : Vertex Gamma cut) :
    Convex ℝ (klein '' closure (componentRegion Gamma cut c)) := by
  rw [← Set.preimage_image_eq (componentRegion Gamma cut c) klein_injective,
    ← klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
    image_preimage_eq_inter_range]
  have hr : range klein = ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
    · intro hw
      exact ⟨kleinHomeomorph.symm ⟨w,hw⟩,
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w,hw⟩)⟩
  rw [hr]
  exact (componentRegion_klein_convex Gamma cut c).closure.inter (convex_ball _ _)

theorem interior_closure_componentRegion (c : Vertex Gamma cut) :
    interior (closure (componentRegion Gamma cut c)) = componentRegion Gamma cut c := by
  let S := componentRegion Gamma cut c
  have hOpen : IsOpen (klein '' S) :=
    klein_chart_openEmbedding.isOpenMap _ (componentRegion_isOpen Gamma cut c)
  have hNe : (interior (klein '' S)).Nonempty := by
    rw [hOpen.interior_eq]
    exact (componentRegion_nonempty Gamma cut c).image klein
  have hf := (componentRegion_klein_convex Gamma cut c).interior_closure_eq_interior_of_nonempty_interior hNe
  change interior (closure S) = S
  rw [← Set.preimage_image_eq S klein_injective,
    ← klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
    ← klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage continuous_klein,
    hf,hOpen.interior_eq]

end WP.V5.Local.CutTree
