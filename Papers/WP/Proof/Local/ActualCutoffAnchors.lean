import Papers.WP.Proof.Local.ActualWindowCapLaw
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalLimitAnchoredIsoperimetry
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard

/-! Transverse anchors from compact smooth cutoffs for the original isoperimetric estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

/-- A finite sum of ordinary smooth local cutoffs is at least one on any
fixed compact subset of the original quotient. -/
private theorem compact_smooth_cutoff (K : Set Q) (hK : IsCompact K) :
    ∃ v : Q → ℝ, (∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ)) ∧
      HasCompactSupport v ∧ ∀ q ∈ K, 1 ≤ v q := by
  classical
  choose Kq v _hKq hInt hDiff hSupp hPos U hOpen hKU hOne using fun q : K =>
    actual_native_smooth_compact_neighborhood_cutoff Γ q.val
  have hCover : K ⊆ ⋃ q : K, U q := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩, hKU ⟨q,hq⟩ (interior_subset (hInt ⟨q,hq⟩))⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hOpen hCover
  refine ⟨fun q => ∑ j ∈ s, v j q, ?_, ?_, ?_⟩
  · intro z
    have hW : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
      isOpen_lt continuous_const Complex.continuous_im
    have hEq : realComplexLift Γ (fun q => ∑ j ∈ s, v j q) =ᶠ[𝓝 (z : ℂ)]
        fun w => ∑ j ∈ s, realComplexLift Γ (v j) w := by
      filter_upwards [hW.mem_nhds z.im_pos] with a ha
      let w : ℍ := ⟨a,ha⟩
      change realComplexLift Γ (fun q => ∑ j ∈ s, v j q) (w : ℂ) =
        ∑ j ∈ s, realComplexLift Γ (v j) (w : ℂ)
      simp only [realComplexLift_projection]
    exact (ContDiffAt.sum (fun j _ => hDiff j z)).congr_of_eventuallyEq hEq
  · have he : (fun q => ∑ j ∈ s, v j q) = ∑ j ∈ s, v j := by
      funext q
      simp only [Finset.sum_apply]
    rw [he]
    exact HasCompactSupport.finset_sum (fun j _ => hSupp j)
  · intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hq)
    obtain ⟨hjs,hjq⟩ := mem_iUnion.mp hj
    have hp := Finset.single_le_sum (fun i _ => hPos i q) hjs
    rw [hOne j hjq] at hp
    exact hp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem native_continuous_of_smooth_lift (v : Q → ℝ)
    (h : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ)) :
    Continuous v := by
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro z
  have hv : v ∘ π = realComplexLift Γ v ∘ UpperHalfPlane.coe := by
    funext w
    exact (realComplexLift_projection Γ v w).symm
  rw [hv]
  exact (h z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem ae_smooth_cutoff_boundary
    (hSard : WP.External.Classical.ScalarPlanarSard) (v : Q → ℝ)
    (h : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ)) :
    ∀ᵐ t : ℝ ∂volume, HasNativeSmoothBoundary Γ (v ⁻¹' Ioi t) := by
  let W := UpperHalfPlane.upperHalfPlaneSet
  have hW : IsOpen W := isOpen_lt continuous_const Complex.continuous_im
  have hDiff : ContDiffOn ℝ (⊤ : ENat) (realComplexLift Γ v) W := by
    intro w hw
    exact (h ⟨w,hw⟩).contDiffWithinAt
  let Z := (realComplexLift Γ v) '' {w ∈ W | fderiv ℝ (realComplexLift Γ v) w = 0}
  have hZ : volume Z = 0 :=
    hSard W hW (realComplexLift Γ v) (hDiff.of_le (by norm_num))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZ] with t htZ
  intro z hz
  have hv : Continuous v := native_continuous_of_smooth_lift Γ v h
  have hLevel := hv.frontier_preimage_subset (Ioi t) hz
  have hvt : v (π z) = t := by simpa only [frontier_Ioi,mem_preimage,mem_singleton_iff] using hLevel
  let g : ℂ → ℝ := fun w => realComplexLift Γ v w - t
  have hzg : realComplexLift Γ v (z : ℂ) = t := (realComplexLift_projection Γ v z).trans hvt
  have hReg : fderiv ℝ (realComplexLift Γ v) (z : ℂ) ≠ 0 := by
    intro hzero
    exact htZ ⟨(z : ℂ),⟨z.im_pos,hzero⟩,hzg⟩
  have hDerivative : fderiv ℝ g (z : ℂ) = fderiv ℝ (realComplexLift Γ v) (z : ℂ) := by
    have hh := ((h z).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_const t (z : ℂ))
    change fderiv ℝ (realComplexLift Γ v - fun _ => t) (z : ℂ) = _
    simpa only [sub_zero] using hh.fderiv
  refine ⟨W,g,hW,z.im_pos,hDiff.sub contDiffOn_const,sub_eq_zero.mpr hzg,hDerivative ▸ hReg,?_⟩
  intro w _
  change t < v (π w) ↔ 0 < realComplexLift Γ v (w : ℂ) - t
  rw [sub_pos,realComplexLift_projection]

omit [IsCancelSMul Γ ℍ] in
/-- The open component of an actual smooth domain keeps the one-sided
smooth boundary of the same quotient. -/
private theorem connected_component_smooth (D : Set Q) (hD : IsOpen D)
    (hSmooth : HasNativeSmoothBoundary Γ D) (q : Q) :
    HasNativeSmoothBoundary Γ (connectedComponentIn D q) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let C := connectedComponentIn D q
  have hC : IsOpen C := hD.connectedComponentIn
  have hSub : C ⊆ D := connectedComponentIn_subset _ _
  have hFront : frontier C ⊆ frontier D := by
    intro p hp
    rw [hC.frontier_eq] at hp
    rw [hD.frontier_eq]
    refine ⟨closure_mono hSub hp.1,?_⟩
    intro hpD
    have hN := hD.connectedComponentIn (x := p) |>.mem_nhds (mem_connectedComponentIn hpD)
    obtain ⟨w,hw,hwC⟩ := mem_closure_iff_nhds.mp hp.1 _ hN
    have he := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwC).symm
    apply hp.2
    change p ∈ connectedComponentIn D q
    rw [← he]
    exact mem_connectedComponentIn hpD
  intro z hz
  obtain ⟨W,g,hW,hzW,hg,hzero,hregular,hSign⟩ := hSmooth z (hFront hz)
  obtain ⟨V,hV,_,hConn⟩ := actual_smooth_domain_preconnected_boundary_slices Γ D hSmooth
    (π z) (hFront hz) univ univ_mem
  obtain ⟨w,hwV,hwC⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) V hV
  have hContained : D ∩ V ⊆ C := by
    change D ∩ V ⊆ connectedComponentIn D q
    rw [connectedComponentIn_eq hwC]
    exact hConn.subset_connectedComponentIn ⟨hSub hwC,hwV⟩ inter_subset_left
  let proj : ℂ → Q := π ∘ UpperHalfPlane.ofComplex
  have hCont : ContinuousAt proj (z : ℂ) :=
    (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) z.im_pos).continuousAt
  have hN : proj ⁻¹' V ∈ 𝓝 (z : ℂ) := by
    apply hCont.preimage_mem_nhds
    simpa only [proj,Function.comp_apply,UpperHalfPlane.ofComplex_apply] using hV
  obtain ⟨W',hW'V,hW',hzW'⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨W ∩ W',g,hW.inter hW',⟨hzW,hzW'⟩,hg.mono inter_subset_left,
    hzero,hregular,fun y hy => ?_⟩
  have hyV := hW'V hy.2
  change π (UpperHalfPlane.ofComplex (y : ℂ)) ∈ V at hyV
  rw [UpperHalfPlane.ofComplex_apply] at hyV
  exact ⟨fun hyC => (hSign y hy.1).mp (hSub hyC), fun hPos =>
    hContained ⟨(hSign y hy.1).mpr hPos,hyV⟩⟩

private theorem hyperbolic_ball_pathConnected (x : ℍ) (r : ℝ) (hr : 0 ≤ r) :
    IsPathConnected (closedBall x r) := by
  refine ⟨x,mem_closedBall_self hr,?_⟩
  intro y hy
  obtain ⟨γ,hγ,⟨a,ha⟩,⟨b,hb⟩,_⟩ :=
    WP.Geometry.HyperbolicDirichlet.kleinSegment_isometric_line x y
  have hU : IsPathConnected (uIcc a b) := (convex_uIcc a b).isPathConnected nonempty_uIcc
  have hPath := (hU.image hγ.continuous).joinedIn
    x ⟨a,left_mem_uIcc,ha⟩ y ⟨b,right_mem_uIcc,hb⟩
  apply hPath.mono
  rintro _ ⟨t,ht,rfl⟩
  have hdist : dist t a ≤ dist b a := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub_right ht.2 _
    · rw [uIcc_comm,uIcc_of_le h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [ht.1]
  have he := hγ.dist_eq t a
  have he' := hγ.dist_eq b a
  rw [ha] at he
  rw [ha,hb] at he'
  exact mem_closedBall.mpr ((he.trans_le hdist).trans (he'.symm.trans_le (mem_closedBall.mp hy)))


omit [IsCancelSMul Γ ℍ] in
private theorem transverse_cutoff_component (D : Set Q) (hDS : HasNativeSmoothBoundary Γ D)
    (u : Q → ℝ) (hu : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ u) (z : ℂ))
    (q : Q) :
    ∀ᵐ t : ℝ ∂volume, HasNativeSmoothBoundary Γ (u ⁻¹' Ioi t) ∧
      NativeBoundariesTransverse Γ D (connectedComponentIn (u ⁻¹' Ioi t) q) := by
  let S := UpperHalfPlane.upperHalfPlaneSet
  let F := realComplexLift Γ u
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hF (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ F z :=
    (hu ⟨z,hz⟩).differentiableAt (by simp)
  have hc := native_continuous_of_smooth_lift Γ u hu
  filter_upwards [actual_smooth_frontier_ae_transverse_to_scalar Γ D hDS S hS F hF,
    ae_smooth_cutoff_boundary Γ WP.External.Classical.scalarPlanarSard_actual u hu] with t ht hs
  refine ⟨hs, ?_⟩
  let U := u ⁻¹' Ioi t
  have hU : IsOpen U := isOpen_Ioi.preimage hc
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let C := connectedComponentIn U q
  have hC : IsOpen C := hU.connectedComponentIn
  have hSub : C ⊆ U := connectedComponentIn_subset _ _
  have hFront : frontier C ⊆ frontier U := by
    intro p hp
    rw [hC.frontier_eq] at hp
    rw [hU.frontier_eq]
    refine ⟨closure_mono hSub hp.1,?_⟩
    intro hpD
    have hN := hU.connectedComponentIn (x := p) |>.mem_nhds (mem_connectedComponentIn hpD)
    obtain ⟨w,hw,hwC⟩ := mem_closure_iff_nhds.mp hp.1 _ hN
    have he := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwC).symm
    apply hp.2
    change p ∈ connectedComponentIn U q
    rw [← he]
    exact mem_connectedComponentIn hpD
  intro z hzD hz
  have hzS : (z : ℂ) ∈ S := z.im_pos
  have ht0 : u (π z) = t := by
    simpa only [frontier_Ioi, mem_preimage, mem_singleton_iff] using
      hc.frontier_preimage_subset (Ioi t) (hFront hz)
  have hzF : F (z : ℂ) = t := (realComplexLift_projection Γ u z).trans ht0
  obtain ⟨W,a,hW,hzW,hA,ha0,hPair,hDef⟩ := ht z hzS hzD hzF
  let b (w : ℂ) := F w - t
  have hbD : HasFDerivAt b (fderiv ℝ F (z : ℂ)) (z : ℂ) := by
    change HasFDerivAt (F - fun _ : ℂ => t) (fderiv ℝ F (z : ℂ)) (z : ℂ)
    simpa only [sub_zero] using (hF _ hzS).hasFDerivAt.sub (hasFDerivAt_const t (z : ℂ))
  have hbC : ContDiffAt ℝ 1 b (z : ℂ) :=
    ((hu z).of_le (by simp)).sub contDiffAt_const
  obtain ⟨V,hV,_,hConn⟩ := actual_smooth_domain_preconnected_boundary_slices Γ U hs
    (π z) (hFront hz) univ univ_mem
  obtain ⟨w,hwV,hwC⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) V hV
  have hContained : U ∩ V ⊆ C := by
    change U ∩ V ⊆ connectedComponentIn U q
    rw [connectedComponentIn_eq hwC]
    exact hConn.subset_connectedComponentIn ⟨hSub hwC,hwV⟩ inter_subset_left
  let proj : ℂ → Q := π ∘ UpperHalfPlane.ofComplex
  have hCont : ContinuousAt proj (z : ℂ) :=
    (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) z.im_pos).continuousAt
  have hN : proj ⁻¹' V ∈ 𝓝 (z : ℂ) := by
    apply hCont.preimage_mem_nhds
    simpa only [proj,Function.comp_apply,UpperHalfPlane.ofComplex_apply] using hV
  obtain ⟨W',hW'V,hW',hzW'⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨W ∩ W',a,b,hW.inter hW',⟨hzW,hzW'⟩,ha0,sub_eq_zero.mpr hzF,
    ((hA.contDiffAt (hW.mem_nhds hzW)).of_le (by simp)),hbC,
    hbD.fderiv.symm ▸ hPair,fun w hw => hDef w hw.1,?_⟩
  intro y hy
  have hyV := hW'V hy.2
  change π (UpperHalfPlane.ofComplex (y : ℂ)) ∈ V at hyV
  rw [UpperHalfPlane.ofComplex_apply] at hyV
  change π y ∈ C ↔ 0 < F (y : ℂ) - t
  rw [sub_pos,show F (y : ℂ) = _ from realComplexLift_projection Γ u y]
  exact ⟨fun hyC => hSub hyC, fun hPos => hContained ⟨hPos,hyV⟩⟩

/-- A fixed compact cutoff supplies transverse connected anchors for all
test domains. A countable cover by perimeter thresholds suffices to
choose one threshold on a set of levels of positive outer measure. -/
private theorem cutoff_transverse_anchored_union (x : ℍ) (K : Set Q) (hK : IsCompact K) :
    let o := π x
    let P (D : Set (OrbitSurface Γ)) := (Measure.hausdorffMeasure 1 (frontier D)).toReal
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set (OrbitSurface Γ)), IsOpen D → IsConnected D →
      IsCompact (closure D) → o ∈ D → HasNativeSmoothBoundary Γ D →
      ∃ A₀ : Set (OrbitSurface Γ), K ⊆ A₀ ∧ o ∈ A₀ ∧ IsOpen A₀ ∧ IsConnected A₀ ∧
        IsCompact (closure A₀) ∧ HasNativeSmoothBoundary Γ A₀ ∧ NativeBoundariesTransverse Γ D A₀ ∧
        IsConnected (D ∪ A₀) ∧ P (D ∪ A₀) ≤ P D + M ∧
        (∀ q ∈ frontier (D ∪ A₀), ∀ V₀ ∈ 𝓝 q,
          ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected ((D ∪ A₀) ∩ V)) ∧
        (∀ A : Set ℍ, IsCompact A →
          Measure.hausdorffMeasure 1
            (frontier (OrbitSurface.projection Γ ⁻¹' (D ∪ A₀)) ∩ A) < ⊤) := by
  dsimp only
  obtain ⟨R,hR,hIncl⟩ := hK.isBounded.subset_closedBall_lt 0 (π x)
  let B := closedBall (π x) R
  have hB : IsConnected B := by
    rw [show B = π '' closedBall x R from (OrbitSurface.image_closedBall_projection Γ x R).symm]
    exact (hyperbolic_ball_pathConnected x R hR.le).isConnected.image _
      (OrbitSurface.continuous_projection Γ).continuousOn
  obtain ⟨v,hv,hSupport,hOne⟩ := compact_smooth_cutoff Γ B (isCompact_closedBall _ _)
  let cuts (t : ℝ) := connectedComponentIn (v ⁻¹' Ioi t) (π x)
  let P (t : ℝ) := (Measure.hausdorffMeasure 1 (frontier (cuts t))).toReal
  let E (n : ℕ) := {t ∈ Ioo (0 : ℝ) 1 | P t ≤ (n : ℝ)}
  have hUnion : ⋃ n, E n = Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact hn.1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_ge (P t)
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, volume (E n) ≠ 0 := by
    by_contra! h
    have he : volume (Ioo (0 : ℝ) 1) = 0 := hUnion ▸ measure_iUnion_null h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at he
    norm_num at he
  refine ⟨n, Nat.cast_nonneg n, fun D hD hDC hDCompact hoD hDS => ?_⟩
  obtain ⟨t,ht,hSmooth,hCross⟩ : ∃ t ∈ E n, HasNativeSmoothBoundary Γ (v ⁻¹' Ioi t) ∧
      NativeBoundariesTransverse Γ D (cuts t) := by
    by_contra! h
    apply hn
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact (transverse_cutoff_component Γ D hDS v hv (π x)).mono fun t ht he => h t he ht.1 ht.2
  let U := v ⁻¹' Ioi t
  have hU : IsOpen U := isOpen_Ioi.preimage (native_continuous_of_smooth_lift Γ v hv)
  have hBsub : B ⊆ U := fun p hp => ht.1.2.trans_le (hOne p hp)
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let L := connectedComponentIn U (π x)
  have hxB : π x ∈ B := mem_closedBall_self hR.le
  have hxD : π x ∈ L := mem_connectedComponentIn (hBsub hxB)
  have hBD : B ⊆ L := hB.isPreconnected.subset_connectedComponentIn hxB hBsub
  have hUC : closure U ⊆ tsupport v := by
    apply closure_mono
    intro q hq
    exact ne_of_gt (ht.1.1.trans hq)
  have hComp : IsCompact (closure L) :=
    hSupport.of_isClosed_subset isClosed_closure
      (closure_mono (connectedComponentIn_subset _ _) |>.trans hUC)
  have hLC : IsConnected L := ⟨⟨π x,hxD⟩,isPreconnected_connectedComponentIn⟩
  have hCon : IsConnected (D ∪ L) :=
    ⟨⟨π x,Or.inl hoD⟩,IsPreconnected.union' ⟨π x,hoD,hxD⟩ hDC.isPreconnected hLC.isPreconnected⟩
  have hLS := connected_component_smooth Γ U hU hSmooth (π x)
  have hP := (actual_precompact_smooth_domain_union_perimeter_le Γ D L hDCompact hComp hDS hLS).2
  exact ⟨L,hIncl.trans hBD,hxD,hU.connectedComponentIn,hLC,hComp,hLS,hCross,hCon,
    hP.trans (add_le_add_right ht.2 _),
    actual_transverse_domain_union_preconnected_boundary_slices Γ D L hD
      hU.connectedComponentIn hDS hLS hCross,
    actual_smooth_domain_union_upstairs_frontier_locally_finite Γ D L hDS hLS⟩

end WP.V5.Local.ConformalWitness.AnchoredHull

open Set MeasureTheory Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ) (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "S" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "A" => OrbitSurface.area l.group
local notation "P" => (Measure.hausdorffMeasure 1 : Measure S)
local notation "p" => (fun D : Set S => ENNReal.toReal (P (frontier D)))

set_option maxHeartbeats 2400000 in
-- The hull comparison uses the full quotient metric and the lifted area.
theorem cutoff_nonnelementary_anchored_isoperimetry
    (h : ℝ) (hh : 0 < h) (hNonElem : ¬ IsCyclic Γ)
    (hBadCaps : ∀ Y : Set S, A Y ≠ 0 →
      sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤)
    (hInfinite : A univ = ⊤)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set S, IsOpen D → IsConnected D →
      IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
      V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤ p D := by
  obtain ⟨Λ,T,_,_,_,hTC,hTx,_,hArea,hHull⟩ :=
    exists_original_nonnelementary_hull_anchor Γ l x hNonElem
  obtain ⟨M,_,hKChoose⟩ := cutoff_transverse_anchored_union l.group x T hTC
  let Y₀ := π '' CoreCover.coreDomain Λ
  let m := sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y₀ ⊆ C})
  have hMfin : m < ⊤ := hBadCaps Y₀ hArea
  refine ⟨anchoredAreaThreshold h M m.toReal, anchoredAreaThreshold_one_le _ _ _, ?_⟩
  intro D hD hDConn hDComp hx hDSmooth hLarge
  obtain ⟨K,hTK,_,hK,_,hKComp,hKSmooth,hCross,hPath,hP,_,_⟩ :=
    hKChoose D hD hDConn hDComp hx hDSmooth
  let Ω := D ∪ K
  have hTΩ : T ⊆ Ω := hTK.trans subset_union_right
  obtain ⟨hNC, hSub⟩ := hHull Ω hTΩ
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace S :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp
    ((hD.union hK).isConnected_iff_isPathConnected.mp hPath)
  obtain ⟨_,c,hSimple,z,_,hz,hFinite,hContain,hFrontier,hPerim,hArea⟩ :=
    actual_original_transverse_union_hull_cap_bounds_of_finite_sides Γ l Ω x D K rfl
      hInfinite hD hK (Or.inl hx) hDComp hKComp hDSmooth hKSmooth hCross hNC
      (fun c _ _ hs => hFiniteSide c hs)
  have hContain' : π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l Ω x) ⊆
      closure (connectedComponentIn (Classes.trace l.group c)ᶜ z) :=
    (original_projected_axes_hull_eq Γ l Ω x) ▸ hContain
  let C := closure (connectedComponentIn (Classes.trace l.group c)ᶜ z)
  have hAnchor : Y₀ ⊆ C := hSub.trans hContain'
  have hΩComp : IsCompact (closure Ω) := by
    rw [show Ω = D ∪ K from rfl, closure_union]
    exact hDComp.union hKComp
  have hΩFinite : A Ω ≠ ⊤ :=
    ne_top_of_le_ne_top hΩComp.measure_lt_top.ne (measure_mono subset_closure)
  have hDΩ : (A D).toReal ≤ (A Ω).toReal :=
    ENNReal.toReal_mono hΩFinite (measure_mono subset_union_left)
  apply anchored_perimeter_lower_of_approximating_caps h M (A D).toReal (p D) m.toReal hh _ hLarge
  intro ε hε
  refine ⟨(A C).toReal, p C, ?_, ?_, ?_⟩
  · linarith only [hPerim.trans hP,hε]
  · linarith only [hDΩ,hP,hArea,hε]
  · intro hBad
    have hcap : C ∈ nativeBadGeodesicCaps l.group h :=
      ⟨hFinite,hBad,c,hSimple,z,hz,rfl,hFrontier⟩
    exact ENNReal.toReal_mono hMfin.ne
      (le_sSup ⟨C,⟨hcap,hAnchor⟩,rfl⟩)

end WP.V5.Local.ConformalWitness.AnchoredHull

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.BadCapAnchor
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

set_option maxHeartbeats 2400000 in
-- Instantiate the native family and both quotient actions at the same WP law.
/-- The anchored inequality holds simultaneously at every physical basepoint
of the same actual WP limit, without any Dirichlet kernel as input. -/
theorem joint_anchored_isoperimetry (lam : ℝ) (hlam : 0 < lam) :
    let lifts := fun Γ : SurfaceGroup => CoherentLift.classicalLift Γ.val.group Γ.property.2
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      (∀ᵐ Γ ∂η, area Γ univ = ⊤) ∧
      ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
        ∀ᵐ Γ ∂η, ∀ x : ℍ,
          let l := lifts Γ
          let _ := CoherentLift.lift_discrete (Deck Γ) l
          let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let _ := CoherentLift.lift_free (Deck Γ) l
          let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
          let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
          let A := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
          ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set Q, IsOpen D → IsConnected D →
            IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
            V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤
              (Measure.hausdorffMeasure 1 (frontier D)).toReal := by
  let lifts := fun Γ : SurfaceGroup => CoherentLift.classicalLift Γ.val.group Γ.property.2
  let S := (markedBoundarySource J₀).slices
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A₀ T₀ AC₀ B₀ W₀ μ₀ S lam hlam
  let _ := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hDensity⟩ :=
    exists_positive_wp_density_sequence jointTheory (G₀) lam hlam.le
  have hGeo' := hGeo.mono (fun Γ hΓ => And.intro hΓ.2.1 hΓ.1)
  obtain ⟨_,_,hCap⟩ := window_bad_cap_moment_and_anchor T₀ μ₀ W₀ S
    quotientClassicalGeometry η hIRS lifts gs ns hs hpos hg lam hlam hDensity hAnnealed hGeo'
  refine ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo.mono (fun _ hΓ => hΓ.2.1),?_⟩
  intro h hh hUpper
  obtain ⟨_,_,_,_,hAnchor⟩ := hCap h hh hUpper
  filter_upwards [hGeo,hAnchor] with Γ hΓ hΓA
  intro x l _ _ _ Q π A
  by_cases hCyclic : IsCyclic (Deck Γ)
  · let _ := hCyclic
    have hCL : IsCyclic l.group :=
      isCyclic_of_injective l.equivalence.toMonoidHom l.equivalence.injective
    have hCoeff : anchoredIsoperimetricCoefficient h ≤ 1 := by
      unfold anchoredIsoperimetricCoefficient
      apply (div_le_iff₀ (by positivity : 0 < 2 * (1+h))).mpr
      linarith only [hh]
    refine ⟨1,le_rfl,?_⟩
    intro D hD hConn hCompact _ hSmooth _
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hCoeff).trans
      (actual_elementary_anchored_perimeter_ge_area l.group hCL D hD hConn hCompact hSmooth)
  · have hBad := native_bad_geodesic_cap_anchor_of_PSL Γ l (quotientClassicalGeometry.geometry Γ) h
      (fun Y hY => (hΓA Y hY).2)
    have hSides : HasFiniteWaistSide l.group := by
      intro c hSimple
      obtain ⟨U,⟨hFin,z,hz,hU⟩,_⟩ := hΓ.2.2 l c hSimple
      exact ⟨z,hz,hU ▸ hFin⟩
    exact cutoff_nonnelementary_anchored_isoperimetry (Deck Γ) l x h hh hCyclic hBad
      ((actual_lift_total_area Γ l).trans hΓ.2.1) hSides

end WP.V5.Local.ConformalWitness.AnchoredHull
