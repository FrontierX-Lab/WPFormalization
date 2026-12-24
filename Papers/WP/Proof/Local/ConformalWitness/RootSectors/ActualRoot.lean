import Papers.WP.Proof.Local.ConformalWitness.RootSectors.FourSectors

/-! The same original native root chart, genuinely restricted to a small
Klein disk: its entire network graph is exactly the four original rays. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.RootSectors

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.RibbonOrder
open WP.Geometry.HyperbolicGaussBonnet

/-- Inside the actual vector's length, the original unit-interval segment
and its normalized positive ray agree exactly, including the vertex. -/
theorem segment_normalized_ray_iff (v : ℂ) (hv : v ≠ 0) (z : ℂ) (hz : ‖z‖ < ‖v‖) :
    (∃ t : unitInterval, z = (t : ℝ) • v) ↔
      ∃ h : ℝ, 0 ≤ h ∧ z = h • (‖v‖⁻¹ • v) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t : ℝ) * ‖v‖, mul_nonneg t.property.1 hn.le, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  · rintro ⟨h, hh, he⟩
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by simp [hn.ne']
    have hnorm : ‖z‖ = h := by
      rw [he, norm_smul, hunit, mul_one, Real.norm_eq_abs, abs_of_nonneg hh]
    have hle : h ≤ ‖v‖ := hnorm ▸ hz.le
    let t : unitInterval := ⟨h / ‖v‖, div_nonneg hh hn.le, (div_le_one hn).mpr hle⟩
    refine ⟨t, ?_⟩
    simpa only [t, smul_smul, div_eq_mul_inv] using he

/-- This is the literal inverse Klein lift on an actual disk contained in
its original unit-disk domain. -/
def diskLift (r : ℝ) (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) : ball (0 : ℂ) r → ℍ :=
  fun z => kleinHomeomorph.symm ⟨z.val, hB z.property⟩

theorem diskLift_klein (r : ℝ) (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1)
    (z : ball (0 : ℂ) r) : klein (diskLift r hB z) = z.val :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

theorem diskLift_isOpenEmbedding (r : ℝ) (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) :
    IsOpenEmbedding (diskLift r hB) := by
  have hc : Continuous (fun z : ball (0 : ℂ) r => (⟨z.val, hB z.property⟩ : ball (0 : ℂ) 1)) :=
    continuous_subtype_val.codRestrict (fun z => hB z.property)
  have ho : IsOpenMap (fun z : ball (0 : ℂ) r => (⟨z.val, hB z.property⟩ : ball (0 : ℂ) 1)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.codRestrict (fun z => hB z.property)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (kleinHomeomorph.symm.continuous.comp hc) ?_ (kleinHomeomorph.symm.isOpenMap.comp ho)
  intro z w he
  apply Subtype.val_injective
  exact (diskLift_klein r hB z).symm.trans ((congrArg klein he).trans (diskLift_klein r hB w))

/-- Smallness is proved from all four ACTUAL nonzero vectors by finite open
intersection, with no chosen positive-radius premise. -/
theorem exists_small_dart_radius {a : Fin 2 → PSL2} (hAlt : alternatingRays a)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ r < delta ∧
      ∀ d : Fin 2 × Bool, r < ‖radialVector (dartElement a d)‖ := by
  let S : Set ℝ := Iio delta ∩ ⋂ d : Fin 2 × Bool, Iio ‖radialVector (dartElement a d)‖
  have ho : IsOpen S := isOpen_Iio.inter (isOpen_iInter_of_finite fun _ => isOpen_Iio)
  have h0 : 0 ∈ S := ⟨hdelta, mem_iInter.mpr (fun d => norm_pos_iff.mpr (dartVector_ne_zero hAlt d))⟩
  obtain ⟨eps, heps, hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  have hm : eps / 2 ∈ S := hb (by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos heps)] using half_lt_self heps)
  exact ⟨eps / 2, half_pos heps, hm.1, mem_iInter.mp hm.2⟩

/-- A true original quotient root disk, with the exact original four-ray
network and projection/inverse-chart graphs, inside every caller open U. -/
theorem exists_actual_root_disk (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hAlt : alternatingRays a) (U : Set (OrbitSurface Gamma))
    (hU : IsOpen U) (hroot : root Gamma ∈ U) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma), projection Gamma = e ∧
      ∃ r : ℝ, ∃ hr : 0 < r, ∃ hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1,
      let L := diskLift r hB
      let F := projection Gamma ∘ L
      IsOpenEmbedding F ∧ range F ⊆ U ∧
        F ⟨0, by simpa only [mem_ball, dist_self] using hr⟩ = root Gamma ∧
        (∀ z, e.symm (F z) = L z ∧ klein (L z) = z.val) ∧
        (∀ z, F z ∈ (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ↔
          ∃ d : Fin 2 × Bool, z.val ∈ positiveRay (dartCircle a hAlt d)) ∧
        (∀ d : Fin 2 × Bool, r < ‖radialVector (dartElement a d)‖) := by
  obtain ⟨e, hpi, heRoot, V, hV, hrootV, hVT, hgraph⟩ :=
    exists_root_radial_chart Gamma a ha hf
  have hI : UpperHalfPlane.I ∈ e.source := by
    have hm := e.map_target (hVT hrootV)
    rwa [heRoot] at hm
  let W := e.source ∩ projection Gamma ⁻¹' (V ∩ U)
  have hW : IsOpen W := e.open_source.inter ((hV.inter hU).preimage (continuous_projection Gamma))
  have hIW : UpperHalfPlane.I ∈ W := ⟨hI, hrootV, hroot⟩
  have hko : IsOpenMap klein :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.comp kleinHomeomorph.isOpenMap
  have h0G : (0 : ℂ) ∈ klein '' W := ⟨UpperHalfPlane.I, hIW, klein_root⟩
  obtain ⟨delta, hdelta, hdeltaG⟩ := Metric.mem_nhds_iff.mp ((hko W hW).mem_nhds h0G)
  obtain ⟨r, hr, hrdelta, hrs⟩ := exists_small_dart_radius hAlt hdelta
  have hrG : ball (0 : ℂ) r ⊆ klein '' W := (ball_subset_ball hrdelta.le).trans hdeltaG
  have hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hrG hz
    rw [← hw]
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one w
  let L := diskLift r hB
  let F := projection Gamma ∘ L
  have hLK (z : ball (0 : ℂ) r) : klein (L z) = z.val := diskLift_klein r hB z
  have hLW (z : ball (0 : ℂ) r) : L z ∈ W := by
    obtain ⟨w, hwW, hw⟩ := hrG z.property
    have he : w = L z := klein_injective (hw.trans (hLK z).symm)
    exact he ▸ hwW
  have hLo : IsOpenEmbedding L := diskLift_isOpenEmbedding r hB
  have hFc : Continuous F := (continuous_projection Gamma).comp hLo.continuous
  have hFi : Function.Injective F := by
    intro z w he
    apply hLo.injective
    apply e.injOn (hLW z).1 (hLW w).1
    rw [← hpi]
    exact he
  have hFo : IsOpenMap F :=
    (CompactTopology.projection_isLocalHomeomorph Gamma).isOpenMap.comp hLo.isOpenMap
  have hchart (z : ball (0 : ℂ) r) : e.symm (F z) = L z := by
    change e.symm (projection Gamma (L z)) = L z
    rw [hpi]
    exact e.left_inv (hLW z).1
  refine ⟨e, hpi, r, hr, hB, ?_⟩
  change IsOpenEmbedding F ∧ _
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hFc hFi hFo,
    ?_, ?_, (fun z => ⟨hchart z, hLK z⟩), ?_, hrs⟩
  · rintro x ⟨z, rfl⟩
    exact (hLW z).2.2
  · change projection Gamma (L ⟨0, _⟩) = projection Gamma UpperHalfPlane.I
    congr 1
    exact klein_injective ((hLK _).trans klein_root.symm)
  · intro z
    change F z ∈ _ ↔ _
    rw [hgraph (F z) (hLW z).2.1, hchart z, hLK z]
    constructor
    · rintro ⟨i, t, ht | ht⟩
      · refine ⟨(i, false), ?_⟩
        change ∃ h : ℝ, 0 ≤ h ∧ z.val = h • (‖radialVector (a i)‖⁻¹ • radialVector (a i))
        exact (segment_normalized_ray_iff _ (dartVector_ne_zero hAlt (i, false)) _
          ((show ‖z.val‖ < r by simpa only [mem_ball, dist_zero_right] using z.property).trans
            (hrs (i, false)))).mp ⟨t, ht⟩
      · refine ⟨(i, true), ?_⟩
        change ∃ h : ℝ, 0 ≤ h ∧ z.val = h • (‖radialVector ((a i)⁻¹)‖⁻¹ • radialVector ((a i)⁻¹))
        exact (segment_normalized_ray_iff _ (dartVector_ne_zero hAlt (i, true)) _
          ((show ‖z.val‖ < r by simpa only [mem_ball, dist_zero_right] using z.property).trans
            (hrs (i, true)))).mp ⟨t, ht⟩
    · rintro ⟨⟨i, b⟩, hm⟩
      cases b
      · have h := (segment_normalized_ray_iff _ (dartVector_ne_zero hAlt (i, false)) _
          ((show ‖z.val‖ < r by simpa only [mem_ball, dist_zero_right] using z.property).trans
            (hrs (i, false)))).mpr hm
        obtain ⟨t, ht⟩ := h
        exact ⟨i, t, Or.inl ht⟩
      · have h := (segment_normalized_ray_iff _ (dartVector_ne_zero hAlt (i, true)) _
          ((show ‖z.val‖ < r by simpa only [mem_ball, dist_zero_right] using z.property).trans
            (hrs (i, true)))).mpr hm
        obtain ⟨t, ht⟩ := h
        exact ⟨i, t, Or.inr ht⟩


/-- The literal actual quotient root disk minus the ENTIRE network is
partitioned into four actual connected sectors, with the original alternating
edge labels and their measured circle order retained. -/
theorem exists_actual_root_sectors (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hAlt : alternatingRays a) (U : Set (OrbitSurface Gamma))
    (hU : IsOpen U) (hroot : root Gamma ∈ U) :
    ∃ r : ℝ, ∃ _hr : 0 < r, ∃ hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1,
      ∃ x y z : NonpoleDart,
      let p := dartCircle a hAlt (0, false)
      let q0 := nonpoleDartCircle a hAlt x
      let q1 := nonpoleDartCircle a hAlt y
      let q2 := nonpoleDartCircle a hAlt z
      let F := projection Gamma ∘ diskLift r hB
      let T : Fin 4 → Set (OrbitSurface Gamma) := fun i =>
        F '' (((↑) : ball (0 : ℂ) r → ℂ) ⁻¹' fourSectors p r q0 q1 q2 i)
      IsOpenEmbedding F ∧ range F ⊆ U ∧
        (∀ i, IsPathConnected (T i)) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
        (⋃ i, T i) = range F \ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ∧
        dartCoordinate a hAlt x < dartCoordinate a hAlt y ∧
        dartCoordinate a hAlt y < dartCoordinate a hAlt z ∧
        ((x.val = (1, false) ∧ y.val = (0, true) ∧ z.val = (1, true)) ∨
          (x.val = (1, true) ∧ y.val = (0, true) ∧ z.val = (1, false))) := by
  obtain ⟨e, _, r, hr, hB, hF, hFU, _, _, hgraph, _⟩ :=
    exists_actual_root_disk Gamma a ha hf hAlt U hU hroot
  obtain ⟨ed, hed0, hed2, hed13, _, x, y, z, hx, hy, hz, hxy, hyz⟩ :=
    exists_calibrated_enumeration hAlt
  let p := dartCircle a hAlt (0, false)
  let q0 := nonpoleDartCircle a hAlt x
  let q1 := nonpoleDartCircle a hAlt y
  let q2 := nonpoleDartCircle a hAlt z
  let F := projection Gamma ∘ diskLift r hB
  let T : Fin 4 → Set (OrbitSurface Gamma) := fun i =>
    F '' (((↑) : ball (0 : ℂ) r → ℂ) ⁻¹' fourSectors p r q0 q1 q2 i)
  have h01 : poleCoordinateHomeomorph p q0 < poleCoordinateHomeomorph p q1 := hxy
  have h12 : poleCoordinateHomeomorph p q1 < poleCoordinateHomeomorph p q2 := hyz
  have hq0 : q0.val = dartCircle a hAlt (ed 1) := congrArg (dartCircle a hAlt) hx
  have hq1 : q1.val = dartCircle a hAlt (ed 2) := congrArg (dartCircle a hAlt) hy
  have hq2 : q2.val = dartCircle a hAlt (ed 3) := congrArg (dartCircle a hAlt) hz
  have hrays : (⋃ d : Fin 2 × Bool, positiveRay (dartCircle a hAlt d)) =
      positiveRay p ∪ positiveRay q0.val ∪ positiveRay q1.val ∪ positiveRay q2.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨d, hd⟩ := mem_iUnion.mp hw
      obtain ⟨j, rfl⟩ := ed.surjective d
      fin_cases j
      · change w ∈ positiveRay (dartCircle a hAlt (ed (0 : Fin 4))) at hd
        rw [hed0] at hd
        exact Or.inl (Or.inl (Or.inl hd))
      · exact Or.inl (Or.inl (Or.inr (hq0 ▸ hd)))
      · exact Or.inl (Or.inr (hq1 ▸ hd))
      · exact Or.inr (hq2 ▸ hd)
    · rintro (((hp | h0) | h1) | h2)
      · exact mem_iUnion.mpr ⟨(0, false), hp⟩
      · exact mem_iUnion.mpr ⟨x.val, h0⟩
      · exact mem_iUnion.mpr ⟨y.val, h1⟩
      · exact mem_iUnion.mpr ⟨z.val, h2⟩
  have hpre : (⋃ i : Fin 4, ((↑) : ball (0 : ℂ) r → ℂ) ⁻¹' fourSectors p r q0 q1 q2 i) =
      {w | F w ∉ (⋃ j : Fin 2, range (projectedSegment Gamma (a j)))} := by
    rw [← preimage_iUnion, fourSectors_cover p r q0 q1 q2 h01 h12, ← hrays]
    ext w
    simp only [mem_preimage, mem_sdiff, w.property, true_and, mem_ofPred_eq, mem_iUnion]
    simpa only [mem_iUnion, F] using (not_congr (hgraph w)).symm
  refine ⟨r, hr, hB, x, y, z, ?_⟩
  change IsOpenEmbedding F ∧ _
  refine ⟨hF, hFU, ?_, ?_, ?_, hxy, hyz, ?_⟩
  · intro i
    have hc := fourSectors_pathConnected p hr q0 q1 q2 h01 h12 i
    have hsub : fourSectors p r q0 q1 q2 i ⊆ ball (0 : ℂ) r := by
      intro w hw
      obtain ⟨_, hwlt, _, _⟩ := (mem_radialSector_iff p r _ w).mp hw
      simpa only [mem_ball, dist_zero_right] using hwlt
    exact (hc.preimage_coe hsub).image hF.continuous
  · intro i j hij
    apply disjoint_left.mpr
    rintro w ⟨v, hvi, hvw⟩ ⟨u, huj, huw⟩
    have hvu : v = u := hF.injective (hvw.trans huw.symm)
    subst u
    exact disjoint_left.mp (fourSectors_pairwise p r q0 q1 q2 h01 h12 hij) hvi huj
  · change (⋃ i : Fin 4, F '' _) = _
    rw [← image_iUnion, hpre]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_range_self v, hv⟩
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, hv, rfl⟩
  · rcases hed13 with h | h
    · exact Or.inl ⟨hx.trans h.1, hy.trans hed2, hz.trans h.2⟩
    · exact Or.inr ⟨hx.trans h.1, hy.trans hed2, hz.trans h.2⟩

end WP.V5.Local.ConformalWitness.RootSectors
