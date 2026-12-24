import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.CapCompactification
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Hausdorff
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ClosedSideProjection
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! The intrinsic actual cusp completion maps into the original filled
quotient by the original subgroup and original cusp-class maps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter Topology MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.ScreenedFiniteCap

private theorem cuspDiskRadius_tendsto_zero :
    Tendsto cuspDiskRadius (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono (fun x hx => Real.sinh_pos_iff.mpr hx)⟩
    have h : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝 (Real.sinh 0)) :=
      Real.continuous_sinh.continuousAt.continuousWithinAt
    simpa only [Real.sinh_zero] using h
  have ht := (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop_of_neg
    (neg_lt_zero.mpr Real.pi_pos)
  change Tendsto (fun e : ℝ => Real.exp (-Real.pi / Real.sinh e)) (𝓝[>] 0) (𝓝 0)
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp ht

private theorem exists_cuspDiskRadius_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < fillCut ∧ cuspDiskRadius d < ε := by
  have hE : ∀ᶠ d in 𝓝[>] (0 : ℝ), cuspDiskRadius d < ε :=
    cuspDiskRadius_tendsto_zero.eventually (eventually_lt_nhds hε)
  have hCut : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < fillCut :=
    nhdsWithin_le_nhds (eventually_lt_nhds fillCut_pos)
  exact (eventually_mem_nhdsWithin.and (hCut.and hE)).exists

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem centerChart_deep_range (c : ParabolicCuspClass Γ)
    (d : ℝ) (hd : 0 < d) (hdfill : d < fillCut) :
    centerChart Γ c '' {s : FillDisk | ‖s.val‖ < cuspDiskRadius d} =
      oldPoint Γ '' cuspClassRegionAt Γ d c ∪ {newPoint Γ c} := by
  have hr := (cuspDiskRadius_strictMono hd hdfill)
  have hr0 := cuspDiskRadius_pos d
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hzero : s.val = 0
    · exact Or.inr (by simp [centerChart, hzero])
    · left
      let v : PuncturedDisk (cuspDiskRadius d) := ⟨s.val, hzero, hs⟩
      refine ⟨classDiskMap Γ d hd c v, ?_, ?_⟩
      · rw [← range_classDiskMap Γ d hd c]
        exact mem_range_self v
      · simp only [centerChart, hzero, ↓reduceDIte]
        exact congrArg (oldPoint Γ) (classDiskMap_depth_compatible Γ d fillCut hd fillCut_pos c
          s.val v.property ⟨hzero, s.property⟩)
  · rintro (⟨q, hq, rfl⟩ | hq)
    · rw [← range_classDiskMap Γ d hd c] at hq
      obtain ⟨w, rfl⟩ := hq
      let s : FillDisk := ⟨w.val, w.property.2.trans hr⟩
      refine ⟨s, w.property.2, ?_⟩
      have hs : s.val ≠ 0 := w.property.1
      simp only [centerChart, hs, ↓reduceDIte]
      exact congrArg (oldPoint Γ) (classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c
        w.val ⟨hs, s.property⟩ w.property)
    · rw [mem_singleton_iff.mp hq]
      refine ⟨⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩, ?_,
        by simp [centerChart]⟩
      change ‖(0 : ℂ)‖ < cuspDiskRadius d
      simpa only [norm_zero] using hr0

variable (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "K" => pieceGroup Γ F z

/-- The original quotient inclusion on old points and the literal finite-cut
parabolic class map on new points. -/
def filledCutInclusion : FilledPoint K → FilledPoint Γ :=
  Sum.elim (oldPoint Γ ∘ ambientMap Γ F z) (newPoint Γ ∘ finiteCutCuspClassMap Γ F z hz)

theorem continuous_filledCutInclusion : Continuous (filledCutInclusion Γ F z hz) := by
  rw [continuous_iff_continuousAt]
  rintro (p | c)
  · apply ((oldPoint_isOpenEmbedding K).continuousAt_iff (g := filledCutInclusion Γ F z hz)
      (x := p)).mp
    exact ((continuous_oldPoint Γ).comp (ambientMap_continuous Γ F z)).continuousAt
  · let c' := finiteCutCuspClassMap Γ F z hz c
    let origin : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
    have hSrc : centerChart K c origin = newPoint K c := by simp [centerChart, origin]
    have hTrg : centerChart Γ c' origin = newPoint Γ c' := by simp [centerChart, origin]
    change ContinuousAt (filledCutInclusion Γ F z hz) (newPoint K c)
    rw [← hSrc, ← (centerChart_isOpenEmbedding K c).continuousAt_iff]
    unfold ContinuousAt
    rw [Function.comp_apply, hSrc]
    change Tendsto (filledCutInclusion Γ F z hz ∘ centerChart K c) (𝓝 origin) (𝓝 (newPoint Γ c'))
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp
      ((continuous_centerChart Γ c').continuousAt.preimage_mem_nhds (hTrg.symm ▸ hV))
    obtain ⟨d, hd, hdFill, hRadius⟩ := exists_cuspDiskRadius_lt ε hε
    apply mem_of_superset (Metric.ball_mem_nhds origin (cuspDiskRadius_pos d))
    intro w hw
    have hNorm : ‖w.val‖ < cuspDiskRadius d := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, origin, dist_zero_right] using hw
    have hwDepth : centerChart K c w ∈
        oldPoint K '' cuspClassRegionAt K d c ∪ {newPoint K c} := by
      rw [← centerChart_deep_range K c d hd hdFill]
      exact mem_image_of_mem _ hNorm
    have hMapDepth : filledCutInclusion Γ F z hz (centerChart K c w) ∈
        oldPoint Γ '' cuspClassRegionAt Γ d c' ∪ {newPoint Γ c'} := by
      rcases hwDepth with ⟨q, hq, hqw⟩ | hC
      · left
        have hAmb := finiteCutCuspRegion_ambient Γ F z hz d c
        exact ⟨ambientMap Γ F z q, hAmb ▸ mem_image_of_mem _ hq, congrArg
          (filledCutInclusion Γ F z hz) hqw⟩
      · rw [mem_singleton_iff.mp hC]
        exact Or.inr rfl
    rw [← centerChart_deep_range Γ c' d hd hdFill] at hMapDepth
    obtain ⟨t, ht, htw⟩ := hMapDepth
    rw [mem_preimage, Function.comp_apply, ← htw]
    apply hSub
    change dist t.val origin.val < ε
    rw [show origin.val = 0 from rfl, dist_zero_right]
    exact ht.trans hRadius

theorem filledCutInclusion_image :
    filledCutInclusion Γ F z hz '' (oldPoint K '' imageDomain K (pieceDomain Γ F z) ∪
      AddedCenters K) =
    oldPoint Γ '' (OrbitSurface.projection Γ '' pieceDomain Γ F z) ∪
      Set.range (newPoint Γ ∘ finiteCutCuspClassMap Γ F z hz) := by
  rw [image_union, image_image, AddedCenters, ← range_comp]
  congr 1
  rw [imageDomain, image_image, image_image]
  rfl

/-- The compact intrinsic filling has its literal image in the original
filled quotient, with precisely its marked cusp centers. -/
theorem actual_filled_cut_side_image_compact
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (hfinite : OrbitSurface.area Γ
      (connectedComponentIn (cutTrace Γ F)ᶜ (OrbitSurface.projection Γ z)) ≠ ⊤) :
    IsCompact (oldPoint Γ '' (OrbitSurface.projection Γ '' pieceDomain Γ F z) ∪
      Set.range (newPoint Γ ∘ finiteCutCuspClassMap Γ F z hz)) := by
  have hCompact := (actual_finite_cut_side_filling_compact Γ F z hz hs hd hfinite).image
    (continuous_filledCutInclusion Γ F z hz)
  rwa [filledCutInclusion_image] at hCompact

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem singleton_waist_cutOpen (c : Classes.Primitive Γ) (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c) :
    x ∈ cutOpen Γ {c} := by
  change OrbitSurface.projection Γ x ∉ cutTrace Γ {c}
  have hTrace : cutTrace Γ {c} = Classes.trace Γ c := by ext p; simp [cutTrace]
  rwa [hTrace]

/-- A separating finite side embeds after filling into the original filled
quotient, with the exact original closed side and no extraneous cusp centers. -/
theorem actual_separating_filled_side_homeomorph
    (c : Classes.Primitive Γ) (x : ℍ) (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (y : OrbitSurface Γ) (hy : y ∉ Classes.trace Γ c)
    (hSep : connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x) ≠
      connectedComponentIn (Classes.trace Γ c)ᶜ y)
    (hFinite : OrbitSurface.area Γ
      (connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x)) ≠ ⊤) :
    let hxCut := singleton_waist_cutOpen Γ c x hx
    let J := pieceGroup Γ {c} x
    let C := pieceDomain Γ {c} x
    Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
      (oldPoint Γ '' closure (connectedComponentIn (Classes.trace Γ c)ᶜ
        (OrbitSurface.projection Γ x)) ∪
        Set.range (newPoint Γ ∘ finiteCutCuspClassMap Γ {c} x hxCut) : Set (FilledPoint Γ))) := by
  classical
  dsimp only
  let hxCut := singleton_waist_cutOpen Γ c x hx
  let J := pieceGroup Γ {c} x
  let C := pieceDomain Γ {c} x
  let S : Set (FilledPoint J) := oldPoint J '' imageDomain J C ∪ AddedCenters J
  let f := filledCutInclusion Γ {c} x hxCut
  have hTrace : cutTrace Γ {c} = Classes.trace Γ c := by ext p; simp [cutTrace]
  have hSimple : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)),
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
        (Ico 0 (Classes.length Γ d)) := by
    intro d hd
    simpa only [Finset.mem_singleton.mp hd] using hs
  have hDis : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)), ∀ e ∈ ({c} : Finset (Classes.Primitive Γ)),
      d ≠ e → Disjoint (Classes.trace Γ d) (Classes.trace Γ e) := by
    intro d hd e he hne
    exact (hne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  have hFin : OrbitSurface.area Γ
      (connectedComponentIn (cutTrace Γ {c})ᶜ (OrbitSurface.projection Γ x)) ≠ ⊤ := by
    simpa only [hTrace] using hFinite
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (actual_finite_cut_side_filling_compact Γ {c} x hxCut hSimple hDis hFin)
  have hOldInj : Set.InjOn (ambientMap Γ {c} x) (imageDomain J C) := by
    rintro q ⟨u, hu, rfl⟩ r ⟨v, hv, rfl⟩ he
    rw [ambientMap_project, ambientMap_project] at he
    obtain ⟨δ, hδ, hAct⟩ := (separate_waist_closed_lift_projection_fiber
      Γ c hs x y hx hy hSep u v hu hv).mp he
    let δJ : J := ⟨δ.val, Subgroup.mem_map.mpr ⟨δ, hδ, rfl⟩⟩
    exact (OrbitSurface.projection_eq_iff J u v).mpr ⟨δJ, hAct⟩
  have hf : Function.Injective (fun p : S => f p.val) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    apply Subtype.ext
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        have hp' : p ∈ imageDomain J C := by
          rcases hp with ⟨u, hu, hup⟩ | ⟨d, hd⟩
          · exact (show u = p from Sum.inl_injective hup) ▸ hu
          · cases hd
        have hq' : q ∈ imageDomain J C := by
          rcases hq with ⟨u, hu, huq⟩ | ⟨d, hd⟩
          · exact (show u = q from Sum.inl_injective huq) ▸ hu
          · cases hd
        exact congrArg (oldPoint J) (hOldInj hp' hq' (Sum.inl_injective he))
      | inr q => cases he
    | inr p =>
      cases q with
      | inl q => cases he
      | inr q =>
        exact congrArg (newPoint J) ((finiteCutCuspClassMap_injective Γ {c} x hxCut)
          (Sum.inr_injective he))
  have hEmbed := ((continuous_filledCutInclusion Γ {c} x hxCut).comp
    (continuous_subtype_val : Continuous (Subtype.val : S → FilledPoint J))).isClosedEmbedding hf
  have hImage : Set.range (fun p : S => f p.val) =
      oldPoint Γ '' closure (connectedComponentIn (Classes.trace Γ c)ᶜ
        (OrbitSurface.projection Γ x)) ∪ Set.range (newPoint Γ ∘ finiteCutCuspClassMap Γ {c} x hxCut) := by
    rw [show Set.range (fun p : S => f p.val) = f '' S from by
      ext p
      constructor
      · rintro ⟨⟨q, hq⟩, hqp⟩
        exact ⟨q, hq, hqp⟩
      · rintro ⟨q, hq, hqp⟩
        exact ⟨⟨q, hq⟩, hqp⟩]
    rw [show f '' S = _ from filledCutInclusion_image Γ {c} x hxCut, ←
      RegionCompletion.closure_ambientComponentImage Γ {c} x hxCut hSimple hDis,
      actual_cut_component_image_eq Γ {c} x hxCut, hTrace]
  exact ⟨hEmbed.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hImage)⟩

/-- On an original infinite-area surface, an actual finite simple-waist side
is automatically separating. Its intrinsic filling is homeomorphic to the
literal compact completion in the original filled surface. -/
theorem actual_finite_waist_filled_side_homeomorph
    (c : Classes.Primitive Γ) (x : ℍ) (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (hFinite : OrbitSurface.area Γ
      (connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x)) ≠ ⊤) :
    let hxCut := singleton_waist_cutOpen Γ c x hx
    let J := pieceGroup Γ {c} x
    let C := pieceDomain Γ {c} x
    Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
      (oldPoint Γ '' closure (connectedComponentIn (Classes.trace Γ c)ᶜ
        (OrbitSurface.projection Γ x)) ∪
        Set.range (newPoint Γ ∘ finiteCutCuspClassMap Γ {c} x hxCut) : Set (FilledPoint Γ))) := by
  let T := Classes.trace Γ c
  let S := connectedComponentIn Tᶜ (OrbitSurface.projection Γ x)
  have hZero : OrbitSurface.area Γ T = 0 := by
    have h := actual_primitive_root_fibre_area_le Γ c 0
    simp only [Real.sinh_zero, mul_zero, ENNReal.ofReal_zero] at h
    apply nonpos_iff_eq_zero.mp ((measure_mono ?_).trans h)
    exact fun _ hp => (infDist_zero_of_mem hp).le
  have hOther : ∃ y ∈ Tᶜ, y ∉ S := by
    by_contra! hall
    have hArea : OrbitSurface.area Γ Tᶜ < ⊤ :=
      (measure_mono hall).trans_lt hFinite.lt_top
    have hTotal := (measure_union_le (μ := OrbitSurface.area Γ) T Tᶜ).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by rw [hZero]; exact ENNReal.zero_lt_top, hArea⟩)
    rw [union_compl_self, hInfinite] at hTotal
    exact (lt_irrefl _) hTotal
  obtain ⟨y, hy, hyS⟩ := hOther
  have hSep : S ≠ connectedComponentIn Tᶜ y := fun h =>
    hyS (h.symm ▸ mem_connectedComponentIn hy)
  exact actual_separating_filled_side_homeomorph Γ c x hx hs y hy hSep hFinite

end WP.V5.Local.ConformalWitness.FiniteCuspCap
