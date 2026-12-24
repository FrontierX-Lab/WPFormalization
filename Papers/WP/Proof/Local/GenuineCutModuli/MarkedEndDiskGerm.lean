import Papers.WP.Proof.Topology.RelativeHomeomorphGerm

/-! A homeomorphism carrying a marked center to another can be adjusted
inside a prescribed neighborhood to carry the actual small end disks,
with their original radial parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric
open scoped Topology

namespace WP.Topology.RelativeHomeomorphGerm

open PlanarDiskCollarGerm RelativeDiskGermChange PlanarChartDisk
open SurfaceMarkedPointMotion (exists_chart_supported_homeomorph)
open WP.External.ShortComplementaryRegionGeometry (ClosedDisk)

/-- An exact signed linear germ in two actual marked end charts can be
imposed by a change supported in any chosen target neighborhood. -/
theorem exists_compact_change_matching_signed_end_germ_with_phase {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : OpenPartialHomeomorph ℂ X) (q : OpenPartialHomeomorph ℂ Y)
    (f : X ≃ₜ Y) (a : ℝ) (U : Set Y) (hU : IsOpen U)
    (hp : 0 ∈ p.source) (hq : 0 ∈ q.source) (hAt : f (p 0) = q 0) (hUq : q 0 ∈ U) :
    ∃ (G : Y ≃ₜ Y) (K : Set Y) (s : ℤ),
      IsCompact K ∧ K ⊆ U ∧ EqOn G id Kᶜ ∧ (s = 1 ∨ s = -1) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), G (f (p z)) = q (signMap s a z) := by
  let P := p.trans (f.toOpenPartialHomeomorph.trans q.symm)
  have hq₀ : q 0 ∈ q.target := q.map_source hq
  have hP₀ : 0 ∈ P.source := by
    change 0 ∈ p.source ∧ f (p 0) ∈ univ ∧ f (p 0) ∈ q.target
    exact ⟨hp,mem_univ _,hAt.symm ▸ hq₀⟩
  have hP0 : P 0 = 0 := by
    change q.symm (f (p 0)) = 0
    rw [hAt,q.left_inv hq]
  have hUopen : IsOpen (q.source ∩ q ⁻¹' U) :=
    q.continuousOn.isOpen_inter_preimage q.open_source hU
  obtain ⟨c,hc,hcU⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds ⟨hq,hUq⟩)
  let R := c / 2
  have hR : 0 < R := half_pos hc
  have hRU : closedBall (0 : ℂ) R ⊆ q.source ∩ q ⁻¹' U :=
    (closedBall_subset_ball (half_lt_self hc)).trans hcU
  have hRP : ∀ᶠ z in 𝓝 (0 : ℂ), P z ∈ ball 0 R :=
    (P.continuousAt hP₀).eventually (hP0.symm ▸ isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨d,hd,hdP⟩ := Metric.mem_nhds_iff.mp (show
      {z | z ∈ P.source ∧ z ∈ ball 0 R ∧ P z ∈ ball 0 R} ∈ 𝓝 (0 : ℂ) from by
    filter_upwards [P.open_source.mem_nhds hP₀,
      isOpen_ball.mem_nhds (mem_ball_self hR),hRP] with z hz hzR hzP
    exact ⟨hz,hzR,hzP⟩)
  let r := d / 2
  have hr : 0 < r := half_pos hd
  have hrP : ∀ z ∈ closedBall (0 : ℂ) r, z ∈ P.source ∧ z ∈ ball 0 R ∧ P z ∈ ball 0 R :=
    fun z hz => hdP (closedBall_subset_ball (half_lt_self hd) hz)
  let O := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => x.val)
    isOpen_univ.isOpenEmbedding_subtypeVal R hR (subset_univ _)
  let D := chartDisk P.open_source (fun x : P.source => P x.val) P.isOpenEmbedding_restrict r hr
    (fun z hz => (hrP z hz).1)
  let E := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => x.val)
    isOpen_univ.isOpenEmbedding_subtypeVal r hr (subset_univ _)
  have hO : range O.map = closedBall (0 : ℂ) R := chartDisk_identity_range R hR
  have hD : range D.map ⊆ interior (range O.map) := by
    rw [hO,interior_closedBall _ hR.ne']
    rintro _ ⟨z,rfl⟩
    exact (hrP _ (diskScale_mem_closedBall r hr z)).2.2
  have hE : range E.map ⊆ interior (range O.map) := by
    rw [chartDisk_identity_range r hr,hO,interior_closedBall _ hR.ne']
    exact fun z hz => (hrP z hz).2.1
  obtain ⟨T,s,hs,hT,hLocal⟩ := relative_disk_germ D E O hD hE a
  have hFix : EqOn T id (closedBall (0 : ℂ) R)ᶜ := by
    apply hT.mono
    rw [hO]
    exact compl_subset_compl.mpr interior_subset
  obtain ⟨G,hG,hGChart⟩ := exists_chart_supported_homeomorph q.symm T _
    (isCompact_closedBall (0 : ℂ) R) (hRU.trans inter_subset_left) hFix
  let K := q '' closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    (q.continuousOn.mono (hRU.trans inter_subset_left))
  have hKU : K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hRU hz).2
  refine ⟨G,K,s,hK,hKU,hG,hs,?_⟩
  have hm (z : ClosedDisk) (hz : ‖z.val‖ ≤ 1/2) :
      G (f (p (r • z.val))) = q (r • signMap s a z.val) := by
    have hPz := (hrP _ (diskScale_mem_closedBall r hr z)).1
    change r • z.val ∈ p.source ∧ f (p (r • z.val)) ∈ univ ∧
      f (p (r • z.val)) ∈ q.target at hPz
    rw [hGChart _ hPz.2.2]
    have he := hLocal z hz
    change T (q.symm (f (p (r • z.val)))) = r • signMap s a z.val at he
    rw [he,OpenPartialHomeomorph.symm_symm]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with z hz
  have hNorm : ‖r⁻¹ • z‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul,div_le_iff₀ hr]
    have h := mem_ball_zero_iff.mp hz
    linarith
  let v : ClosedDisk := ⟨r⁻¹ • z,by
    change dist (r⁻¹ • z) 0 ≤ 1
    rw [dist_zero_right]
    exact hNorm.trans (by norm_num)⟩
  have hv := hm v hNorm
  have hScale : r • v.val = z := smul_inv_smul₀ hr.ne' z
  rwa [← signMap_smul,hScale] at hv

/-- The original zero-phase form of the compactly supported signed
chart correction. -/
theorem exists_compact_change_matching_signed_end_germ {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : OpenPartialHomeomorph ℂ X) (q : OpenPartialHomeomorph ℂ Y)
    (f : X ≃ₜ Y) (U : Set Y) (hU : IsOpen U)
    (hp : 0 ∈ p.source) (hq : 0 ∈ q.source) (hAt : f (p 0) = q 0) (hUq : q 0 ∈ U) :
    ∃ (G : Y ≃ₜ Y) (K : Set Y) (s : ℤ),
      IsCompact K ∧ K ⊆ U ∧ EqOn G id Kᶜ ∧ (s = 1 ∨ s = -1) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), G (f (p z)) = q (signMap s 0 z) :=
  exists_compact_change_matching_signed_end_germ_with_phase p q f 0 U hU hp hq hAt hUq

/-- Choose the compatible one of two original reflected germs, and match
the desired chart exactly by a change with specified local support. -/
theorem exists_compact_correction_matching_reflected_candidates {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : OpenPartialHomeomorph ℂ X) (q : OpenPartialHomeomorph ℂ Y)
    (f₀ f₁ : X ≃ₜ Y) (a : ℝ) (U : Set Y) (hU : IsOpen U)
    (hp : 0 ∈ p.source) (hq : 0 ∈ q.source) (hAt : f₀ (p 0) = q 0) (hUq : q 0 ∈ U)
    (hReflection : ∀ᶠ w in 𝓝 (0 : ℂ), f₁ (p w) = f₀ (p (reflectedAtPhase a w))) :
    ∃ (G : Y ≃ₜ Y) (F : X ≃ₜ Y), EqOn G id Uᶜ ∧
      (F = f₀.trans G ∨ F = f₁.trans G) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), F (p w) = q w := by
  obtain ⟨G,K,s,_,hKU,hGK,hs,hEq⟩ :=
    exists_compact_change_matching_signed_end_germ_with_phase p q f₀ a U hU hp hq hAt hUq
  have hG : EqOn G id Uᶜ := hGK.mono (compl_subset_compl.mpr hKU)
  rcases hs with hs | hs
  · exact ⟨G,f₀.trans G,hG,Or.inl rfl,by simpa [hs,signMap] using hEq⟩
  · refine ⟨G,f₁.trans G,hG,Or.inr rfl,?_⟩
    have ha : Tendsto (reflectedAtPhase a) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have he := (reflectedAtPhase a).continuous.continuousAt (x := (0 : ℂ))
      change Tendsto _ (𝓝 0) (𝓝 (reflectedAtPhase a 0)) at he
      rwa [reflectedAtPhase_zero] at he
    have hEq' : ∀ᶠ z in 𝓝 (0 : ℂ), G (f₀ (p z)) = q (reflectedAtPhase a z) := by
      simpa [hs,signMap] using hEq
    filter_upwards [hReflection,ha.eventually hEq'] with w hw hw'
    change G (f₁ (p w)) = q w
    rw [hw,hw',reflectedAtPhase_involutive]

end WP.Topology.RelativeHomeomorphGerm
