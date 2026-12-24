import Papers.WP.Proof.Local.CutTree.WallChambers

/-! For a complete original lifted wall, the two neighboring chambers are
the same along the entire wall. Their exact germs follow from local finiteness. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.CyclicBoundary
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem exists_wall_germ (hs : IsSimpleCut Gamma cut) (L : LiftedWall Gamma cut)
    {x : ℍ} (hx : x ∈ L.val) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧ IsPreconnected U ∧
      ∀ M : LiftedWall Gamma cut, M ≠ L → Disjoint U M.val := by
  have hn := (native_lifted_walls_locallyFinite Gamma cut).iInter_compl_mem_nhds
    (native_lifted_wall_closed Gamma cut) x
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hn
  let O := klein '' ball x r
  have hO : IsOpen O := klein_chart_openEmbedding.isOpenMap _ isOpen_ball
  have hxO : klein x ∈ O := mem_image_of_mem klein (mem_ball_self hr)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  let U := klein ⁻¹' ball (klein x) d
  have hUx : x ∈ U := mem_ball_self hd
  have hImg : klein '' U = ball (klein x) d := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro w hw
    obtain ⟨y,_,rfl⟩ := hD hw
    exact mem_image_of_mem klein hw
  have hcon : IsPreconnected U := by
    apply klein_chart_openEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
    rw [hImg]
    exact (convex_ball _ _).isPreconnected
  refine ⟨U,isOpen_ball.preimage continuous_klein,hUx,hcon,fun M hML => ?_⟩
  apply Set.disjoint_left.mpr
  intro y hy hyM
  obtain ⟨z,hz,hze⟩ := hD hy
  have hyB : y ∈ ball x r := klein_injective hze ▸ hz
  have hxM : x ∉ M.val := fun he => Set.disjoint_left.mp
    (native_lifted_walls_disjoint Gamma cut hs hML) he hx
  exact (mem_iInter₂.mp (hSub hyB) M hxM) hyM

private theorem closure_affine_positive (f : ℂ →ᴬ[ℝ] ℝ) (hf : f.contLinear ≠ 0)
    {q : ℂ} (hq : f q = 0) : q ∈ closure {w | 0 < f w} := by
  have hh := supporting_zero_mem_frontier {w | f w ≤ 0} f hf
    (fun _ hz => hz) (show f q ≤ 0 from hq.le) hq
  rw [frontier_eq_closure_inter_closure] at hh
  simpa only [Set.compl_ofPred, not_le] using hh.2

theorem wall_both_signs_in_neighborhood (L : LiftedWall Gamma cut)
    {x : ℍ} (hx : x ∈ L.val) (U : Set ℍ) (hU : IsOpen U) (hxU : x ∈ U) :
    (∃ y ∈ U, 0 < wallValue Gamma cut L y) ∧ (∃ y ∈ U, wallValue Gamma cut L y < 0) := by
  let f := wallAffine Gamma cut L
  have hf : f (klein x) = 0 := (wallValue_eq_zero_iff Gamma cut L x).mpr hx
  have hfi : f.contLinear ≠ 0 := wallAffine_nondegenerate Gamma cut L
  have hU' := (klein_chart_openEmbedding.isOpenMap U hU).mem_nhds (mem_image_of_mem klein hxU)
  constructor
  · obtain ⟨_,⟨y,hy,rfl⟩,hpos⟩ :=
      mem_closure_iff_nhds.mp (closure_affine_positive f hfi hf) _ hU'
    exact ⟨y,hy,hpos⟩
  · have hni : (-f).contLinear ≠ 0 := by simpa using hfi
    have hnf : (-f) (klein x) = 0 := by simp [hf]
    obtain ⟨_,⟨y,hy,rfl⟩,hn⟩ :=
      mem_closure_iff_nhds.mp (closure_affine_positive (-f) hni hnf) _ hU'
    refine ⟨y,hy,?_⟩
    change 0 < -f (klein y) at hn
    exact neg_pos.mp hn

private theorem same_sign_on_preconnected (M : LiftedWall Gamma cut)
    {U : Set ℍ} (hU : IsPreconnected U) (hUM : Disjoint U M.val)
    {x y : ℍ} (hx : x ∈ U) (hy : y ∈ U) :
    (0 < wallValue Gamma cut M x ↔ 0 < wallValue Gamma cut M y) := by
  have hn (z : ℍ) (hz : z ∈ U) : wallValue Gamma cut M z ≠ 0 := fun he =>
    Set.disjoint_left.mp hUM hz ((wallValue_eq_zero_iff Gamma cut M z).mp he)
  rcases same_strict_sign hU _ (wallValue_continuous Gamma cut M).continuousOn hn x y hx hy with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1.not_gt h.2.not_gt

private theorem corner_cut_mem (L : LiftedWall Gamma cut)
    {U : Set ℍ} (hdis : ∀ M : LiftedWall Gamma cut, M ≠ L → Disjoint U M.val)
    {y : ℍ} (hy : y ∈ U) (hyn : wallValue Gamma cut L y ≠ 0) :
    y ∈ cutOpen Gamma cut := by
  apply (mem_cutOpen_iff_wallValue Gamma cut y).mpr
  intro M hzero
  by_cases hML : M = L
  · exact hyn (hML ▸ hzero)
  · exact Set.disjoint_left.mp (hdis M hML) hy ((wallValue_eq_zero_iff Gamma cut M y).mp hzero)

/-- Each genuine lifted wall lies in the frontiers of its two opposite
chambers and every local germ is covered by these two and the line itself. -/
theorem wall_two_chambers (hs : IsSimpleCut Gamma cut) (L : LiftedWall Gamma cut) :
    ∃ c d : Vertex Gamma cut, c ≠ d ∧
      (∃ p ∈ componentRegion Gamma cut c, 0 < wallValue Gamma cut L p) ∧
      (∃ p ∈ componentRegion Gamma cut d, wallValue Gamma cut L p < 0) ∧
      L.val ⊆ frontier (componentRegion Gamma cut c) ∧
      L.val ⊆ frontier (componentRegion Gamma cut d) ∧
      ∀ x ∈ L.val, ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧
        U ⊆ L.val ∪ componentRegion Gamma cut c ∪ componentRegion Gamma cut d := by
  obtain ⟨a,ha,hL⟩ := native_lifted_wall_isLine Gamma cut L
  have hLpre : IsPreconnected L.val := hL ▸ isPreconnected_range ha.continuous
  let x := a 0
  have hx : x ∈ L.val := hL.subset (mem_range_self 0)
  obtain ⟨U,hU,hxU,hUc,hDis⟩ := exists_wall_germ Gamma cut hs L hx
  obtain ⟨⟨p,hp,hpos⟩,⟨q,hq,hneg⟩⟩ := wall_both_signs_in_neighborhood Gamma cut L hx U hU hxU
  let pC : CutPoint Gamma cut := ⟨p,corner_cut_mem Gamma cut L hDis hp hpos.ne'⟩
  let qC : CutPoint Gamma cut := ⟨q,corner_cut_mem Gamma cut L hDis hq hneg.ne⟩
  let c : Vertex Gamma cut := ConnectedComponents.mk pC
  let d : Vertex Gamma cut := ConnectedComponents.mk qC
  have hpC : p ∈ componentRegion Gamma cut c := ⟨pC.property,rfl⟩
  have hqC : q ∈ componentRegion Gamma cut d := ⟨qC.property,rfl⟩
  have hcd : c ≠ d := by
    intro he
    exact hneg.not_gt ((same_wall_sign_of_component Gamma cut L d (he ▸ hpC) hqC).mp hpos)
  have hOther (M : LiftedWall Gamma cut) (hML : M ≠ L) {y : ℍ} (hy : y ∈ L.val)
      {V : Set ℍ} (hV : IsPreconnected V) (hyV : y ∈ V)
      (hVM : Disjoint V M.val) {z : ℍ} (hz : z ∈ V) :
      ((0 < wallValue Gamma cut M p ↔ 0 < wallValue Gamma cut M z) ∧
        (0 < wallValue Gamma cut M q ↔ 0 < wallValue Gamma cut M z)) := by
    have hl := same_sign_on_preconnected Gamma cut M hLpre
      (native_lifted_walls_disjoint Gamma cut hs hML.symm) hx hy
    have hv := same_sign_on_preconnected Gamma cut M hV hVM hyV hz
    exact ⟨(same_sign_on_preconnected Gamma cut M hUc (hDis M hML) hp hxU).trans (hl.trans hv),
      (same_sign_on_preconnected Gamma cut M hUc (hDis M hML) hq hxU).trans (hl.trans hv)⟩
  have hFaces {y : ℍ} (hy : y ∈ L.val) {V : Set ℍ} (hV : IsPreconnected V) (hyV : y ∈ V)
      (hD : ∀ M : LiftedWall Gamma cut, M ≠ L → Disjoint V M.val)
      {z : ℍ} (hz : z ∈ V) :
      (0 < wallValue Gamma cut L z → z ∈ componentRegion Gamma cut c) ∧
        (wallValue Gamma cut L z < 0 → z ∈ componentRegion Gamma cut d) := by
    constructor
    · intro hsz
      let zC : CutPoint Gamma cut := ⟨z,corner_cut_mem Gamma cut L hD hz hsz.ne'⟩
      refine ⟨zC.property,(component_eq_of_wallSigns Gamma cut pC zC ?_).symm⟩
      intro M
      by_cases hm : M = L
      · subst M
        exact iff_of_true hpos hsz
      · exact (hOther M hm hy hV hyV (hD M hm) hz).1
    · intro hsz
      let zC : CutPoint Gamma cut := ⟨z,corner_cut_mem Gamma cut L hD hz hsz.ne⟩
      refine ⟨zC.property,(component_eq_of_wallSigns Gamma cut qC zC ?_).symm⟩
      intro M
      by_cases hm : M = L
      · subst M
        exact iff_of_false hneg.not_gt hsz.not_gt
      · exact (hOther M hm hy hV hyV (hD M hm) hz).2
  refine ⟨c,d,hcd,⟨p,hpC,hpos⟩,⟨q,hqC,hneg⟩,?_,?_,?_⟩
  · intro y hy
    refine ⟨mem_closure_iff_nhds.mpr ?_,fun hyn =>
      ((mem_cutOpen_iff_wallValue Gamma cut y).mp (interior_subset hyn).1 L)
        ((wallValue_eq_zero_iff Gamma cut L y).mpr hy)⟩
    intro W hW
    obtain ⟨V,hVOpen,hyV,hV,hD⟩ := exists_wall_germ Gamma cut hs L hy
    obtain ⟨W',hW'Sub,hW'Open,hyW'⟩ := _root_.mem_nhds_iff.mp hW
    obtain ⟨z,hz,hzpos⟩ := (wall_both_signs_in_neighborhood Gamma cut L hy (W' ∩ V)
      (hW'Open.inter hVOpen) ⟨hyW',hyV⟩).1
    exact ⟨z,hW'Sub hz.1,(hFaces hy hV hyV hD hz.2).1 hzpos⟩
  · intro y hy
    refine ⟨mem_closure_iff_nhds.mpr ?_,fun hyn =>
      ((mem_cutOpen_iff_wallValue Gamma cut y).mp (interior_subset hyn).1 L)
        ((wallValue_eq_zero_iff Gamma cut L y).mpr hy)⟩
    intro W hW
    obtain ⟨V,hVOpen,hyV,hV,hD⟩ := exists_wall_germ Gamma cut hs L hy
    obtain ⟨W',hW'Sub,hW'Open,hyW'⟩ := _root_.mem_nhds_iff.mp hW
    obtain ⟨z,hz,hzneg⟩ := (wall_both_signs_in_neighborhood Gamma cut L hy (W' ∩ V)
      (hW'Open.inter hVOpen) ⟨hyW',hyV⟩).2
    exact ⟨z,hW'Sub hz.1,(hFaces hy hV hyV hD hz.2).2 hzneg⟩
  · intro y hy
    obtain ⟨V,hVOpen,hyV,hV,hD⟩ := exists_wall_germ Gamma cut hs L hy
    refine ⟨V,hVOpen,hyV,fun z hz => ?_⟩
    rcases lt_trichotomy (wallValue Gamma cut L z) 0 with hd | h0 | hc
    · exact Or.inr ((hFaces hy hV hyV hD hz).2 hd)
    · exact Or.inl (Or.inl ((wallValue_eq_zero_iff Gamma cut L z).mp h0))
    · exact Or.inl (Or.inr ((hFaces hy hV hyV hD hz).1 hc))

end WP.V5.Local.CutTree
