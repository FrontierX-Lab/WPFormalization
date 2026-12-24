import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskPermutation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspRelabelling
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCapDiskGluing

/-! Exact cusp relabelling on the fixed-depth compact truncation of the
original reference surface, using the same filled quotient and real necks. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.RelativeHomeomorphGerm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "I" => ParabolicCuspClass Γ
local notation "P" => (fun c : I => (centerFilledChart Γ c).symm)
local notation "a" => cuspDiskRadius
local notation "K" d:max => deepParabolicTruncation Γ d

private theorem filledEndChart_source (c : I) :
    (P c).source = {z : ℂ | ‖z‖ < fillRadius} := by
  rw [OpenPartialHomeomorph.symm_source,centerFilledChart,OpenPartialHomeomorph.trans_target,
    diskInclusionPartial_target]
  have hE : (centerInclusionPartial Γ c).symm.target = univ := by
    rw [OpenPartialHomeomorph.symm_target,centerInclusionPartial_source]
  rw [hE,preimage_univ,inter_univ]

private theorem filledEndChart_apply (c : I) (z : ℂ) (hz : ‖z‖ < fillRadius) :
    P c z = centerChart Γ c ⟨z,hz⟩ := by
  let v : FillDisk := ⟨z,hz⟩
  have hV : diskInclusionPartial  v = z := rfl
  have he : diskInclusionPartial.symm z = v := by
    rw [← hV,diskInclusionPartial.left_inv (by rw [diskInclusionPartial_source]; trivial)]
  change centerInclusionPartial Γ c (diskInclusionPartial.symm z) = _
  rw [he]
  rfl

/-- The fixed reference filled chart's actual closed disk is the whole
given-depth cusp closure and its actual new center. -/
theorem reference_filledEndChart_image_closedBall (c : I) (d : ℝ)
    (hd : 0 < d) (hdF : d < fillCut) :
    P c '' closedBall (0 : ℂ) (a d) =
      oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c} := by
  rw [← range_closedCenterDisk_at_depth Γ c d hd hdF]
  have hD := cuspDiskRadius_strictMono hd hdF
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' : ‖z‖ ≤ a d := mem_closedBall_zero_iff.mp hz
    refine ⟨⟨z,hz'⟩,?_⟩
    rw [filledEndChart_apply Γ c z (hz'.trans_lt hD)]
    rfl
  · rintro ⟨z,rfl⟩
    refine ⟨z.val,mem_closedBall_zero_iff.mpr z.property,?_⟩
    rw [filledEndChart_apply Γ c z.val (z.property.trans_lt hD)]
    rfl

/-- The open disk in the same original filled end chart is the strict
original cusp tail with its center adjoined. -/
theorem reference_filledEndChart_image_ball (c : I) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut) :
    P c '' ball (0 : ℂ) (a d) =
      oldPoint Γ '' cuspClassRegionAt Γ d c ∪ {newPoint Γ c} := by
  rw [← range_classDiskMap Γ d hd c]
  have hD := cuspDiskRadius_strictMono hd hdF
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hZ : ‖z‖ < a d := mem_ball_zero_iff.mp hz
    rw [filledEndChart_apply Γ c z (hZ.trans hD)]
    by_cases he : z = 0
    · right
      simp [centerChart,he]
    · left
      let v : PuncturedDisk fillRadius := ⟨z,he,hZ.trans hD⟩
      let u : PuncturedDisk (a d) := ⟨z,he,hZ⟩
      refine ⟨classDiskMap Γ d hd c u,mem_range_self u,?_⟩
      rw [← classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c z v.property u.property]
      exact (centerChart_puncture Γ c v).symm
  · rintro (⟨_,⟨v,rfl⟩,rfl⟩ | h)
    · have hz : ‖v.val‖ < a d := v.property.2
      refine ⟨v.val,mem_ball_zero_iff.mpr hz,?_⟩
      rw [filledEndChart_apply Γ c v.val (hz.trans hD),
        ← classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c v.val
          ⟨v.property.1,hz.trans hD⟩ v.property]
      exact centerChart_puncture Γ c ⟨v.val,v.property.1,hz.trans hD⟩
    · rw [mem_singleton_iff.mp h]
      refine ⟨0,mem_ball_self (cuspDiskRadius_pos d),?_⟩
      rw [filledEndChart_apply Γ c 0 (by simpa only [norm_zero] using cuspDiskRadius_pos fillCut)]
      simp [centerChart]

private theorem reference_filledEndChart_interior (c : I) (d : ℝ)
    (hd : 0 < d) (hdF : d < fillCut) :
    interior (P c '' closedBall (0 : ℂ) (a d)) = P c '' ball (0 : ℂ) (a d) := by
  let K₀ := closedBall (0 : ℂ) (a d)
  have hSub : K₀ ⊆ (P c).source := by
    rw [filledEndChart_source]
    intro z hz
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (cuspDiskRadius_strictMono hd hdF)
  have hSource := (P c).open_source
  have hEmb : IsOpenEmbedding (fun x : (P c).source => P c x.val) :=
    (P c).isOpenEmbedding_restrict
  have hImg (s : Set ℂ) (h : s ⊆ (P c).source) :
      (fun x : (P c).source => P c x.val) '' (Subtype.val ⁻¹' s) = P c '' s := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,h hz⟩,hz,rfl⟩
  rw [← hImg K₀ hSub,← WP.Topology.PlanarChartDisk.image_interior_of_openEmbedding hEmb,
    ← hSource.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage continuous_subtype_val,
    hImg _ (interior_subset.trans hSub),interior_closedBall _ (cuspDiskRadius_pos d).ne']

private theorem reference_filledEndChart_frontier (c : I) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut) :
    frontier (P c '' closedBall (0 : ℂ) (a d)) =
      oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) := by
  have hClosed : IsClosed (P c '' closedBall (0 : ℂ) (a d)) := by
    exact ((isCompact_closedBall _ _).image_of_continuousOn ((P c).continuousOn.mono (by
      intro z hz
      rw [filledEndChart_source]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt (cuspDiskRadius_strictMono hd hdF)))).isClosed
  rw [hClosed.frontier_eq,reference_filledEndChart_interior Γ c d hd hdF,
    reference_filledEndChart_image_ball Γ c d hd hdF,reference_filledEndChart_image_closedBall Γ c d hd hdF,
    (isOpen_cuspClassRegionAt Γ d c).frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩ | hc,hn⟩
    · exact ⟨y,⟨hy,fun hy' => hn (Or.inl ⟨y,hy',rfl⟩)⟩,rfl⟩
    · exact (hn (Or.inr hc)).elim
  · rintro ⟨y,⟨hy,hn⟩,rfl⟩
    refine ⟨Or.inl ⟨y,hy,rfl⟩,?_⟩
    rintro (⟨z,hz,he⟩ | he)
    · exact hn ((Sum.inl.inj he) ▸ hz)
    · cases he

private theorem reference_core_eq_compl_open_filled_end_disks (d : ℝ)
    (hd : 0 < d) (hdF : d < fillCut) :
    oldPoint Γ '' K d = (⋃ c : I, interior (P c '' closedBall (0 : ℂ) (a d)))ᶜ := by
  ext x
  cases x with
  | inl x =>
    constructor
    · rintro ⟨y,hy,he⟩ h
      have hxy : y = x := Sum.inl.inj he
      subst y
      obtain ⟨c,hc⟩ := mem_iUnion.mp h
      rw [reference_filledEndChart_interior Γ c d hd hdF,
        reference_filledEndChart_image_ball Γ c d hd hdF] at hc
      rcases hc with ⟨y,hy',he⟩ | he
      · change x ∉ parabolicThinPart Γ d at hy
        exact hy (by
          rw [parabolicThinPart_eq_cuspClassRegions]
          exact mem_iUnion.mpr ⟨c,(Sum.inl.inj he) ▸ hy'⟩)
      · cases he
    · intro hx
      refine ⟨x,?_ ,rfl⟩
      change x ∉ parabolicThinPart Γ d
      rw [parabolicThinPart_eq_cuspClassRegions]
      intro hx'
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx'
      apply hx
      refine mem_iUnion.mpr ⟨c,?_⟩
      rw [reference_filledEndChart_interior Γ c d hd hdF,
        reference_filledEndChart_image_ball Γ c d hd hdF]
      exact Or.inl ⟨x,hc,rfl⟩
  | inr c =>
    constructor
    · rintro ⟨y,_,he⟩
      cases he
    · intro hx
      apply False.elim
      apply hx
      refine mem_iUnion.mpr ⟨c,?_⟩
      rw [reference_filledEndChart_interior Γ c d hd hdF,
        reference_filledEndChart_image_ball Γ c d hd hdF]
      exact Or.inr rfl

/-- A prescribed permutation of the literal reference cusps is realized on
the fixed-depth compact carrier and every actual original horocycle, with
a fixed germ at the protected original interior points. -/
theorem exists_reference_filled_fixed_depth_end_permutation
    (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d e : ℝ) (hd : 0 < d) (hde : d < e)
    (he : e < fillCut) (σ : Equiv.Perm I) (Q : Set (OrbitSurface Γ)) (hQ : Q.Finite)
    (hQOut : ∀ c : I, Disjoint Q (closure (cuspClassRegionAt Γ e c))) :
    ∃ (F : FilledPoint Γ ≃ₜ FilledPoint Γ) (U : Set (FilledPoint Γ)),
      IsOpen U ∧ oldPoint Γ '' Q ⊆ U ∧ EqOn F id U ∧
      F '' (oldPoint Γ '' K d) = oldPoint Γ '' K d ∧
      ∀ c : I, F '' (oldPoint Γ '' frontier (cuspClassRegionAt Γ d c)) =
        oldPoint Γ '' frontier (cuspClassRegionAt Γ d (σ c)) := by
  classical
  let : Finite I := finite_parabolicCuspClass Γ hΓ
  let : Fintype I := Fintype.ofFinite I
  let A (c : I) := P c '' closedBall (0 : ℂ) (a e)
  let B (c : I) := P c '' closedBall (0 : ℂ) (a d)
  have hF : d < fillCut := hde.trans he
  have he0 : 0 < e := hd.trans hde
  have hChart (c : I) : closedBall (0 : ℂ) (a e) ⊆ (P c).source := by
    rw [filledEndChart_source]
    exact fun z hz => (mem_closedBall_zero_iff.mp hz).trans_lt (cuspDiskRadius_strictMono he0 he)
  have hDis : Pairwise (fun c c' : I => Disjoint (A c) (A c')) := by
    intro c c' hne
    have hSep := cuspClassClosedTails_pairwiseDisjoint Γ e he0 (he.trans_le fillCut_small) hne
    change Disjoint (P c '' closedBall (0 : ℂ) (a e)) (P c' '' closedBall (0 : ℂ) (a e))
    rw [reference_filledEndChart_image_closedBall Γ c e he0 he,
      reference_filledEndChart_image_closedBall Γ c' e he0 he]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨x,hx,rfl⟩ | h
    · rcases hy with ⟨y,hy,hyx⟩ | heq
      · exact Set.disjoint_left.mp hSep hx ((Sum.inl.inj hyx) ▸ hy)
      · cases heq
    · rw [mem_singleton_iff.mp h] at hy
      rcases hy with ⟨y,hy,heq⟩ | heq
      · cases heq
      · exact hne (Sum.inr.inj (mem_singleton_iff.mp heq))
  obtain ⟨f,_,V,hV,hQV,hFix,_,hCenters⟩ :=
    exists_filled_homeomorph_permuting_centers Γ (Equiv.refl I) σ Q hQ
  let U := V ∩ (⋃ c, A c)ᶜ
  have hAclosed (c : I) : IsClosed (A c) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((P c).continuousOn.mono (hChart c))).isClosed
  have hU : IsOpen U := hV.inter (isClosed_iUnion_of_finite hAclosed).isOpen_compl
  have hQU : oldPoint Γ '' Q ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hQV ⟨x,hx,rfl⟩,?_⟩
    intro hh
    obtain ⟨c,hc⟩ := mem_iUnion.mp hh
    change oldPoint Γ x ∈ P c '' closedBall (0 : ℂ) (a e) at hc
    rw [reference_filledEndChart_image_closedBall Γ c e he0 he] at hc
    rcases hc with ⟨y,hy,heq⟩ | heq
    · exact Set.disjoint_left.mp (hQOut c) hx ((Sum.inl.inj heq) ▸ hy)
    · cases heq
  have hUD (c : I) : Disjoint U (A c) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx.2 (mem_iUnion.mpr ⟨c,hy⟩))
  have hZero (c : I) : P c 0 = newPoint Γ c := by
    rw [filledEndChart_apply Γ c 0 (by simpa only [norm_zero] using cuspDiskRadius_pos fillCut)]
    simp [centerChart]
  have hCenter (c : I) : f (P c 0) = P (σ c) 0 := by
    rw [hZero c,hZero (σ c)]
    exact hCenters c
  obtain ⟨F,hFU,hDisk⟩ := exists_homeomorph_matching_marked_end_disks P
    (fun _ => a d) (fun _ => a e) (fun _ => cuspDiskRadius_pos d)
    (fun _ => cuspDiskRadius_strictMono hd hde) hChart hDis σ f hCenter U hUD
    (fun _ hx => hFix _ hx.1)
  have hInterior (c : I) : F '' interior (B c) = interior (B (σ c)) := by
    rw [F.image_interior]
    exact congrArg interior (hDisk c)
  have hUnion : F '' (⋃ c, interior (B c)) = ⋃ c, interior (B c) := by
    rw [image_iUnion]
    simp_rw [hInterior]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨c,hc⟩ => ⟨σ c,hc⟩,fun ⟨c,hc⟩ => ⟨σ.symm c,by rwa [σ.apply_symm_apply]⟩⟩
  have hCore : F '' (oldPoint Γ '' K d) = oldPoint Γ '' K d := by
    rw [reference_core_eq_compl_open_filled_end_disks Γ d hd hF,F.image_compl,hUnion]
  refine ⟨F,U,hU,hQU,hFU,hCore,fun c => ?_⟩
  rw [← reference_filledEndChart_frontier Γ c d hd hF,
    ← reference_filledEndChart_frontier Γ (σ c) d hd hF,F.image_frontier,hDisk c]

/-- Every permutation of the actual labelled boundary circles extends
over the same original reference compact truncation. -/
theorem exists_reference_compact_core_end_permutation
    (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
    (σ : Equiv.Perm I) :
    ∃ H : K d ≃ₜ K d,
      ∀ c : I, H '' {q | q.val ∈ frontier (cuspClassRegionAt Γ d c)} =
        {q | q.val ∈ frontier (cuspClassRegionAt Γ d (σ c))} := by
  obtain ⟨e,hde,he⟩ := exists_between hdF
  obtain ⟨F,_,_,_,_,hCore,hNeck⟩ :=
    exists_reference_filled_fixed_depth_end_permutation Γ hΓ d e hd hde he σ ∅
      finite_empty (fun _ => Set.disjoint_left.mpr (fun _ hx _ => hx.elim))
  let C := oldPoint Γ '' K d
  let E : K d ≃ₜ C := (oldPoint_isOpenEmbedding Γ).isEmbedding.homeomorphImage (K d)
  have hE (p : K d) : (E p).val = oldPoint Γ p.val := rfl
  have hC (x : FilledPoint Γ) : x ∈ C ↔ F x ∈ C := by
    rw [← F.injective.mem_set_image,show F '' C = C from hCore]
  let H : K d ≃ₜ K d := E.trans ((F.subtype hC).trans E.symm)
  have hH (x : K d) : oldPoint Γ (H x).val = F (oldPoint Γ x.val) := by
    have h := congrArg Subtype.val (E.apply_symm_apply ((F.subtype hC) (E x)))
    exact h
  refine ⟨H,fun c => ?_⟩
  have hz (x : K d) :
      x.val ∈ frontier (cuspClassRegionAt Γ d c) ↔
        (H x).val ∈ frontier (cuspClassRegionAt Γ d (σ c)) := by
    have hL : oldPoint Γ x.val ∈ oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) ↔
        x.val ∈ frontier (cuspClassRegionAt Γ d c) :=
      (oldPoint_isOpenEmbedding Γ).injective.mem_set_image
    have hR : oldPoint Γ (H x).val ∈ oldPoint Γ '' frontier (cuspClassRegionAt Γ d (σ c)) ↔
        (H x).val ∈ frontier (cuspClassRegionAt Γ d (σ c)) :=
      (oldPoint_isOpenEmbedding Γ).injective.mem_set_image
    rw [← hL,← hR,hH,← hNeck,F.injective.mem_set_image]
  have hEq : {q : K d | q.val ∈ frontier (cuspClassRegionAt Γ d c)} =
      H ⁻¹' {q : K d | q.val ∈ frontier (cuspClassRegionAt Γ d (σ c))} :=
    Set.ext hz
  rw [hEq,H.image_preimage]

end WP.V5.Local.MarkedReference
