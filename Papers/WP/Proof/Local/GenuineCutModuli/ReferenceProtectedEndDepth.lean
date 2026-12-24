import Papers.WP.Proof.Local.GenuineCutModuli.ClosedEndRadiusTransport
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceCompactEndPermutation
import Mathlib.Order.Filter.Finite
import Papers.WP.Proof.Local.MarkedReference.ActualReferenceAttachingLabels

/-! A finite protected subset of the interior of the original reference
compact truncation stays away from the actual larger closed cusp disks
for sufficiently close larger depth. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Set Metric Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem reference_center_chart_inv_source (c : ParabolicCuspClass Γ) :
    (centerFilledChart Γ c).symm.source = {z : ℂ | ‖z‖ < fillRadius} := by
  rw [OpenPartialHomeomorph.symm_source,centerFilledChart,OpenPartialHomeomorph.trans_target,
    diskInclusionPartial_target]
  have hE : (centerInclusionPartial Γ c).symm.target = univ := by
    rw [OpenPartialHomeomorph.symm_target,centerInclusionPartial_source]
  rw [hE,preimage_univ,inter_univ]

/-- There is a larger original cusp depth whose closed tails still avoid
the finite protected interior marks of the original compact reference. -/
theorem exists_reference_larger_depth_avoiding_closed_tails
    (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
    (A : Set (OrbitSurface Γ)) (hA : A.Finite)
    (hOut : ∀ c : ParabolicCuspClass Γ, Disjoint A (closure (cuspClassRegionAt Γ d c))) :
    ∃ e : ℝ, d < e ∧ e < fillCut ∧
      ∀ c : ParabolicCuspClass Γ, Disjoint A (closure (cuspClassRegionAt Γ e c)) := by
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hΓ
  have hRadius : ContinuousAt cuspDiskRadius d :=
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div Real.continuous_sinh.continuousAt
        (Real.sinh_pos_iff.mpr hd).ne'))
  have hD : ∀ᶠ e in 𝓝 d, 0 < e ∧ e < fillCut := isOpen_Ioo.mem_nhds ⟨hd,hdF⟩
  have hD' (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) (hx : x ∈ A) :
      ∀ᶠ e in 𝓝 d, x ∉ closure (cuspClassRegionAt Γ e c) := by
    let P := (centerFilledChart Γ c).symm
    let y := oldPoint Γ x
    have hC (e : ℝ) (he : 0 < e) (heF : e < fillCut) :
        y ∈ P '' closedBall (0 : ℂ) (cuspDiskRadius e) ↔ x ∈ closure (cuspClassRegionAt Γ e c) := by
      rw [reference_filledEndChart_image_closedBall Γ c e he heF]
      constructor
      · rintro (⟨z,hz,heq⟩ | h)
        · exact (Sum.inl.inj heq) ▸ hz
        · have heq := mem_singleton_iff.mp h
          change Sum.inl x = Sum.inr c at heq
          cases heq
      · intro h
        exact Or.inl ⟨x,h,rfl⟩
    have hChart (e : ℝ) (he : 0 < e) (heF : e < fillCut) :
        closedBall (0 : ℂ) (cuspDiskRadius e) ⊆ P.source := by
      rw [reference_center_chart_inv_source]
      exact fun z hz => (mem_closedBall_zero_iff.mp hz).trans_lt (cuspDiskRadius_strictMono he heF)
    by_cases hy : y ∈ P.target
    · let u := P.symm y
      have hEq : P u = y := P.right_inv hy
      have hLt : cuspDiskRadius d < ‖u‖ := by
        apply lt_of_not_ge
        intro hu
        exact Set.disjoint_left.mp (hOut c) hx ((hC d hd hdF).mp
          ⟨u,mem_closedBall_zero_iff.mpr hu,hEq⟩)
      have he : ∀ᶠ e in 𝓝 d, cuspDiskRadius e < ‖u‖ :=
        hRadius.eventually (isOpen_Iio.mem_nhds hLt)
      filter_upwards [hD,he] with e hE hLt'
      intro h
      obtain ⟨v,hv,hvEq⟩ := (hC e hE.1 hE.2).mpr h
      have hVu : v = u := P.injOn (hChart e hE.1 hE.2 hv) (P.map_target hy) (hvEq.trans hEq.symm)
      subst v
      exact hLt'.not_ge (mem_closedBall_zero_iff.mp hv)
    · filter_upwards [hD] with e hE
      intro h
      obtain ⟨v,hv,heq⟩ := (hC e hE.1 hE.2).mpr h
      exact hy (heq ▸ P.map_source (hChart e hE.1 hE.2 hv))
  have he : ∀ᶠ e in 𝓝 d,
      e < fillCut ∧ ∀ c : ParabolicCuspClass Γ, Disjoint A (closure (cuspClassRegionAt Γ e c)) := by
    have hAll := Filter.eventually_all.mpr fun c : ParabolicCuspClass Γ =>
      (Filter.eventually_all_finite hA).mpr (hD' c)
    filter_upwards [hD,hAll] with e hE hs
    exact ⟨hE.2,fun c => Set.disjoint_left.mpr (fun x hx => hs c x hx)⟩
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Ioi d))
  have hRight : ∀ᶠ e in 𝓝[>] d, d < e := self_mem_nhdsWithin
  obtain ⟨e,he0,heF,hs⟩ := (hRight.and he').exists
  exact ⟨e,he0,heF,hs⟩

/-- The original fixed-depth cusp permutation extends over the complete
reference quotient with its literal ends, fixing a germ at the protected
interior point. -/
theorem exists_reference_completed_cusp_permutation_preserves_radius
    (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
    (σ : Equiv.Perm (ParabolicCuspClass Γ)) (x : OrbitSurface Γ)
    (hx : ∀ c : ParabolicCuspClass Γ, x ∉ closure (cuspClassRegionAt Γ d c)) :
    let S := actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
    ∃ H : OrbitSurface Γ ≃ₜ OrbitSurface Γ,
      H '' deepParabolicTruncation Γ d = deepParabolicTruncation Γ d ∧
      (∀ c, H '' S.ends c = S.ends (σ c)) ∧ S.MapsRadius S σ H ∧
      ∀ᶠ y in 𝓝 x, H y = y := by
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hΓ
  let K := deepParabolicTruncation Γ d
  let S := actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
  have hOut : ∀ c : ParabolicCuspClass Γ,
      Disjoint ({x} : Set (OrbitSurface Γ)) (closure (cuspClassRegionAt Γ d c)) := by
    intro c
    exact Set.disjoint_left.mpr (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hx c)
  obtain ⟨e,hde,he,hEx⟩ := exists_reference_larger_depth_avoiding_closed_tails Γ hΓ d hd hdF
    {x} (finite_singleton x) hOut
  obtain ⟨F,U,hU,hxU,hFU,hCore,hNeck⟩ := exists_reference_filled_fixed_depth_end_permutation Γ
    hΓ d e hd hde he σ {x} (finite_singleton x) hEx
  let C := oldPoint Γ '' K
  let E : K ≃ₜ C := (oldPoint_isOpenEmbedding Γ).isEmbedding.homeomorphImage K
  have hC (y : FilledPoint Γ) : y ∈ C ↔ F y ∈ C := by
    rw [← F.injective.mem_set_image,show F '' C = C from hCore]
  let h : K ≃ₜ K := E.trans ((F.subtype hC).trans E.symm)
  have hh (p : K) : oldPoint Γ (h p).val = F (oldPoint Γ p.val) :=
    congrArg Subtype.val (E.apply_symm_apply ((F.subtype hC) (E p)))
  have hNeck' (c : ParabolicCuspClass Γ) (p : K) :
      p.val ∈ frontier (cuspClassRegionAt Γ d c) ↔
        (h p).val ∈ frontier (cuspClassRegionAt Γ d (σ c)) := by
    have hL : oldPoint Γ p.val ∈ oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) ↔
        p.val ∈ frontier (cuspClassRegionAt Γ d c) :=
      (oldPoint_isOpenEmbedding Γ).injective.mem_set_image
    have hR : oldPoint Γ (h p).val ∈ oldPoint Γ '' frontier (cuspClassRegionAt Γ d (σ c)) ↔
        (h p).val ∈ frontier (cuspClassRegionAt Γ d (σ c)) :=
      (oldPoint_isOpenEmbedding Γ).injective.mem_set_image
    rw [← hL,← hR,hh,← hNeck,F.injective.mem_set_image]
  have hEnd (c : ParabolicCuspClass Γ) (p : K) :
      p.val ∈ S.ends c ↔ p.val ∈ frontier (cuspClassRegionAt Γ d c) := by
    change p.val ∈ closure (cuspClassRegionAt Γ d c) ↔ _
    rw [(isOpen_cuspClassRegionAt Γ d c).frontier_eq]
    have hp := p.property
    change p.val ∉ parabolicThinPart Γ d at hp
    rw [parabolicThinPart_eq_cuspClassRegions] at hp
    exact ⟨fun hp' => ⟨hp',fun h => hp (mem_iUnion.mpr ⟨c,h⟩)⟩,fun hp' => hp'.1⟩
  have hMatch (c : ParabolicCuspClass Γ) (p : K) :
      p.val ∈ S.ends c ↔ (h p).val ∈ (S.reindex σ).ends c :=
    (hEnd c p).trans ((hNeck' c p).trans (hEnd (σ c) (h p)).symm)
  have hK : IsClosed K := (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Γ d).isClosed_compl
  obtain ⟨θ,H,hH,hEnds⟩ := coreAndClosedCylinders_homeomorph_matching_attach S (S.reindex σ) hK hK h hMatch
  have hCore' : H '' K = K := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      rw [hH ⟨y,hy⟩]
      exact (h ⟨y,hy⟩).property
    · intro y hy
      obtain ⟨z,hz⟩ := h.surjective ⟨y,hy⟩
      exact ⟨z.val,z.property,(hH z).trans (congrArg Subtype.val hz)⟩
  have hE (c : ParabolicCuspClass Γ) : H '' S.ends c = S.ends (σ c) := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      rw [hEnds c ⟨y,hy⟩]
      exact ((S.extendAngle (S.reindex σ) θ c) ⟨y,hy⟩).property
    · intro y hy
      obtain ⟨z,hz⟩ := (S.extendAngle (S.reindex σ) θ c).surjective ⟨y,hy⟩
      exact ⟨z.val,z.property,(hEnds c z).trans (congrArg Subtype.val hz)⟩
  refine ⟨H,hCore',hE,S.mapsRadius_of_extendAngle S σ θ H hEnds,?_⟩
  have hV : IsOpen ((⋃ c : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ d c))ᶜ) :=
    (isClosed_iUnion_of_finite (fun _ => isClosed_closure)).isOpen_compl
  have hxV : x ∈ ((⋃ c : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ d c))ᶜ) := by
    rintro h
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    exact hx c hc
  have hxU' : oldPoint Γ x ∈ U := hxU ⟨x,mem_singleton _,rfl⟩
  filter_upwards [hV.mem_nhds hxV,(hU.preimage (continuous_oldPoint Γ)).mem_nhds hxU'] with y hyV hyU
  have hyK : y ∈ K := by
    change y ∉ parabolicThinPart Γ d
    rw [parabolicThinPart_eq_cuspClassRegions]
    rintro hy
    obtain ⟨c,hc⟩ := mem_iUnion.mp hy
    exact hyV (mem_iUnion.mpr ⟨c,subset_closure hc⟩)
  have heq := hh ⟨y,hyK⟩
  rw [hFU hyU] at heq
  exact (hH ⟨y,hyK⟩).trans ((oldPoint_isOpenEmbedding Γ).injective heq)

/-- The original fixed-depth cut, labelled end and common germ interface. -/
theorem exists_reference_completed_cusp_permutation
    (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
    (σ : Equiv.Perm (ParabolicCuspClass Γ)) (x : OrbitSurface Γ)
    (hx : ∀ c : ParabolicCuspClass Γ, x ∉ closure (cuspClassRegionAt Γ d c)) :
    let S := actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
    ∃ H : OrbitSurface Γ ≃ₜ OrbitSurface Γ,
      H '' deepParabolicTruncation Γ d = deepParabolicTruncation Γ d ∧
      (∀ c, H '' S.ends c = S.ends (σ c)) ∧
      ∀ᶠ y in 𝓝 x, H y = y := by
  obtain ⟨H,hCore,hEnds,_,hGerm⟩ :=
    exists_reference_completed_cusp_permutation_preserves_radius Γ hΓ d hd hdF σ x hx
  exact ⟨H,hCore,hEnds,hGerm⟩

end WP.V5.Local.MarkedReference
