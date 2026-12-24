import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenSmoothBoundary
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLevelLength

/-! Actual physical boundary length of signed smooth domains, including the
original lift and the union used in the anchored perimeter argument. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal NNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

/-- A valid signed local boundary function vanishes on the actual lifted frontier. -/
theorem local_signed_frontier_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (D : Set (OrbitSurface Γ))
    (W : Set ℂ) (hW : IsOpen W) (g : ℂ → ℝ) (hC : ContinuousOn g W)
    (hg : ∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔ 0 < g (w : ℂ)))
    (w : ℍ) (hw : (w : ℂ) ∈ W) (hwD : w ∈ frontier (OrbitSurface.projection Γ ⁻¹' D)) :
    g (w : ℂ) = 0 := by
  let E := UpperHalfPlane.coe ⁻¹' W
  have hE : IsOpen E := hW.preimage UpperHalfPlane.continuous_coe
  have hN : E ∈ 𝓝 w := hE.mem_nhds hw
  have hF : ContinuousAt (g ∘ UpperHalfPlane.coe) w :=
    ((hC.comp UpperHalfPlane.continuous_coe.continuousOn fun _ h => h).continuousAt hN)
  rcases lt_trichotomy (g (w : ℂ)) 0 with hlt | he | hgt
  · have hNeg : {v : ℍ | g (v : ℂ) < 0} ∈ 𝓝 w :=
      hF.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
    obtain ⟨v, ⟨hv, hVn⟩, hVp⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hwD) _
      (inter_mem hN hNeg)
    exact (not_lt_of_gt hVn ((hg v hv).mp hVp)).elim
  · exact he
  · have hpos : {v : ℍ | 0 < g (v : ℂ)} ∈ 𝓝 w :=
      hF.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    have hD : OrbitSurface.projection Γ ⁻¹' D ∈ 𝓝 w :=
      mem_of_superset (inter_mem hN hpos) (fun v hv => (hg v hv.1).mpr hv.2)
    exact (hwD.2 (mem_interior_iff_mem_nhds.mpr hD)).elim

/-- A smooth original boundary has actual local Lipschitz arc charts in
its upstairs frontier, with no global compactness premise. -/
theorem actual_smooth_domain_upstairs_frontier_local_arc
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hSmooth : HasNativeSmoothBoundary Γ D)
    (z : ℍ) (hz : z ∈ frontier (OrbitSurface.projection Γ ⁻¹' D)) :
    ∃ (A : Set ℍ) (a b : ℝ) (f : ℝ → ℍ) (K : ℝ≥0),
      IsOpen A ∧ z ∈ A ∧ LipschitzOnWith K f (Icc a b) ∧
      A ∩ frontier (OrbitSurface.projection Γ ⁻¹' D) ⊆ f '' Icc a b := by
  have hMap := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hF := hMap.preimage_frontier_eq_frontier_preimage (OrbitSurface.continuous_projection Γ) D
  have hz' : OrbitSurface.projection Γ z ∈ frontier D := by
    change z ∈ OrbitSurface.projection Γ ⁻¹' frontier D
    rwa [hF]
  obtain ⟨W, g, hW, hzW, hg, hZero, hNZ, hDef⟩ := hSmooth z hz'
  have hG : ContDiffAt ℝ 1 g (z : ℂ) :=
    (hg.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)
  obtain ⟨A,a,b,f,K,hA,hzA,hLip,hCov⟩ := actual_plane_regular_level_local_arc g z 0 hZero hG hNZ
  refine ⟨A ∩ UpperHalfPlane.coe ⁻¹' W,a,b,f,K,
    hA.inter (hW.preimage UpperHalfPlane.continuous_coe), ⟨hzA,hzW⟩,hLip,?_⟩
  rintro w ⟨⟨hwA,hwW⟩,hwF⟩
  exact hCov ⟨hwA, local_signed_frontier_zero Γ D W hW g hg.continuousOn hDef w hwW hwF⟩

/-- The genuine upstairs frontier of an original smooth domain has finite
physical length on every compact set, as required by the funnel estimate. -/
theorem actual_smooth_domain_upstairs_frontier_locally_finite
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hSmooth : HasNativeSmoothBoundary Γ D)
    (K : Set ℍ) (hK : IsCompact K) :
    Measure.hausdorffMeasure 1 (frontier (OrbitSurface.projection Γ ⁻¹' D) ∩ K) < ⊤ := by
  let T := frontier (OrbitSurface.projection Γ ⁻¹' D) ∩ K
  have hTc : IsCompact T := hK.of_isClosed_subset (isClosed_frontier.inter hK.isClosed)
    inter_subset_right
  apply hausdorff_one_finite_of_compact_arc_cover T hTc
  intro q
  obtain ⟨V,a,b,f,K,hOpen,hMem,hLip,hCov⟩ :=
    actual_smooth_domain_upstairs_frontier_local_arc Γ D hSmooth q q.property.1
  exact ⟨V,a,b,f,K,hOpen,hMem,hLip,fun w hw => hCov ⟨hw.2,hw.1.1⟩⟩

/-- The ordinary compact smooth boundary has finite physical perimeter
on the original quotient itself. -/
theorem actual_precompact_smooth_domain_perimeter_finite
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hD : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary Γ D) :
    Measure.hausdorffMeasure 1 (frontier D) < ⊤ := by
  have hMap := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hF := hMap.preimage_frontier_eq_frontier_preimage (OrbitSurface.continuous_projection Γ) D
  apply hausdorff_one_finite_of_compact_arc_cover (frontier D)
    (hD.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  rintro ⟨q,hq⟩
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  have hz : z ∈ frontier (OrbitSurface.projection Γ ⁻¹' D) := hF ▸ hq
  obtain ⟨A,a,b,f,K,hOpen,hMem,hLip,hCov⟩ :=
    actual_smooth_domain_upstairs_frontier_local_arc Γ D hSmooth z hz
  let V := OrbitSurface.projection Γ '' A
  have hV : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hOpen
  have hProj : LipschitzOnWith K (OrbitSurface.projection Γ ∘ f) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (OrbitSurface.dist_projection_le Γ _ _).trans (hLip.dist_le_mul x hx y hy)
  refine ⟨V,a,b,OrbitSurface.projection Γ ∘ f,K,hV,⟨z,hMem,rfl⟩,hProj,?_⟩
  rintro p ⟨hp, ⟨w,hw,rfl⟩⟩
  obtain ⟨s,hs,he⟩ := hCov ⟨hw, hF ▸ hp⟩
  exact ⟨s,hs,congrArg (OrbitSurface.projection Γ) he⟩

/-- The exact unsmoothed union in the anchored argument has physical
perimeter at most the sum of the original two perimeters. -/
theorem actual_domain_union_perimeter_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D K : Set (OrbitSurface Γ)) :
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    H (frontier (D ∪ K)) ≤ H (frontier D) + H (frontier K) :=
  (measure_mono ((frontier_union_subset D K).trans
    (union_subset_union inter_subset_left inter_subset_right))).trans (measure_union_le _ _)


/-- The lifted boundary of a union of two original smooth domains has
finite length on each compact set. The literal union may have corners. -/
theorem actual_smooth_domain_union_upstairs_frontier_locally_finite
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (D K : Set (OrbitSurface Γ))
    (hD : HasNativeSmoothBoundary Γ D) (hK : HasNativeSmoothBoundary Γ K)
    (A : Set ℍ) (hA : IsCompact A) :
    Measure.hausdorffMeasure 1 (frontier (OrbitSurface.projection Γ ⁻¹' (D ∪ K)) ∩ A) < ⊤ := by
  let U := OrbitSurface.projection Γ ⁻¹' D
  let V := OrbitSurface.projection Γ ⁻¹' K
  have hU := actual_smooth_domain_upstairs_frontier_locally_finite Γ D hD A hA
  have hV := actual_smooth_domain_upstairs_frontier_locally_finite Γ K hK A hA
  have hSub : frontier (U ∪ V) ∩ A ⊆ (frontier U ∩ A) ∪ (frontier V ∩ A) := by
    rintro z ⟨hz, hzA⟩
    rcases frontier_union_subset U V hz with hu | hv
    · exact Or.inl ⟨hu.1,hzA⟩
    · exact Or.inr ⟨hv.2,hzA⟩
  change Measure.hausdorffMeasure 1 (frontier (OrbitSurface.projection Γ ⁻¹' (D ∪ K)) ∩ A) < ⊤
  rw [preimage_union]
  exact ((measure_mono hSub).trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hU,hV⟩)

/-- Exact real perimeter control of the same unsmoothed original union,
with no extra charge for the corners. -/
theorem actual_precompact_smooth_domain_union_perimeter_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (D K : Set (OrbitSurface Γ))
    (hD : IsCompact (closure D)) (hK : IsCompact (closure K))
    (hDS : HasNativeSmoothBoundary Γ D) (hKS : HasNativeSmoothBoundary Γ K) :
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    H (frontier (D ∪ K)) < ⊤ ∧
      (H (frontier (D ∪ K))).toReal ≤ (H (frontier D)).toReal + (H (frontier K)).toReal := by
  dsimp only
  have hd := actual_precompact_smooth_domain_perimeter_finite Γ D hD hDS
  have hk := actual_precompact_smooth_domain_perimeter_finite Γ K hK hKS
  have h := actual_domain_union_perimeter_le Γ D K
  dsimp only at h
  have ht := ENNReal.add_lt_top.mpr ⟨hd,hk⟩
  refine ⟨h.trans_lt ht, ?_⟩
  simpa only [ENNReal.toReal_add hd.ne hk.ne] using ENNReal.toReal_mono ht.ne h

end WP.V5.Local.ConformalWitness.AnchoredHull
