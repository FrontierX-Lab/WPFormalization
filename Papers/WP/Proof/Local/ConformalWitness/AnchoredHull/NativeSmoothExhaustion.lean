import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeCapacityCutoff
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.External.Classical.ScalarPlanarSard

/-! An exhaustion of the literal complete hyperbolic quotient by connected
smooth domains. The sole analytic input is the ordinary planar Morse–Sard
statement for one real function on an open subset. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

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
    have hW : IsOpen UpperHalfPlane.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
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
private theorem regular_smooth_superlevel
    (hSard : WP.External.Classical.ScalarPlanarSard) (v : Q → ℝ)
    (h : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, HasNativeSmoothBoundary Γ (v ⁻¹' Ioi t) := by
  let W := UpperHalfPlane.upperHalfPlaneSet
  have hW : IsOpen W := isOpen_lt continuous_const Complex.continuous_im
  have hDiff : ContDiffOn ℝ (⊤ : ENat) (realComplexLift Γ v) W := by
    intro w hw
    exact (h ⟨w,hw⟩).contDiffWithinAt
  let Z := (realComplexLift Γ v) '' {w ∈ W | fderiv ℝ (realComplexLift Γ v) w = 0}
  have hZ : volume Z = 0 :=
    hSard W hW (realComplexLift Γ v) (hDiff.of_le (by norm_num))
  have hExist : ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ Z := by
    by_contra! hf
    have hZero := measure_mono_null hf hZ
    rw [Real.volume_Ioo] at hZero
    norm_num at hZero
  obtain ⟨t,ht,htZ⟩ := hExist
  refine ⟨t,ht,?_⟩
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

private theorem smooth_connected_around_compact
    (hSard : WP.External.Classical.ScalarPlanarSard) (x : ℍ)
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (K : Set Q) (hK : IsCompact K) :
    ∃ D : Set Q, K ⊆ D ∧ IsOpen D ∧ IsConnected D ∧ IsCompact (closure D) ∧
      π x ∈ D ∧ (frontier D).Nonempty ∧ HasNativeSmoothBoundary Γ D := by
  obtain ⟨R,hR,hIncl⟩ := hK.isBounded.subset_closedBall_lt 0 (π x)
  let B := closedBall (π x) R
  have hB : IsConnected B := by
    rw [show B = π '' closedBall x R from (OrbitSurface.image_closedBall_projection Γ x R).symm]
    exact (hyperbolic_ball_pathConnected x R hR.le).isConnected.image _
      (OrbitSurface.continuous_projection Γ).continuousOn
  obtain ⟨v,hv,hSupport,hOne⟩ := compact_smooth_cutoff Γ B (isCompact_closedBall _ _)
  obtain ⟨t,ht,hSmooth⟩ := regular_smooth_superlevel Γ hSard v hv
  let U := v ⁻¹' Ioi t
  have hU : IsOpen U := isOpen_Ioi.preimage (native_continuous_of_smooth_lift Γ v hv)
  have hBsub : B ⊆ U := fun p hp => ht.2.trans_le (hOne p hp)
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let D := connectedComponentIn U (π x)
  have hxB : π x ∈ B := mem_closedBall_self hR.le
  have hxD : π x ∈ D := mem_connectedComponentIn (hBsub hxB)
  have hBD : B ⊆ D := hB.isPreconnected.subset_connectedComponentIn hxB hBsub
  have hUC : closure U ⊆ tsupport v := by
    apply closure_mono
    intro q hq
    exact ne_of_gt (ht.1.trans hq)
  have hComp : IsCompact (closure D) :=
    hSupport.of_isClosed_subset isClosed_closure (closure_mono (connectedComponentIn_subset _ _) |>.trans hUC)
  have hFront : (frontier D).Nonempty := by
    let : ConnectedSpace ℍ := planeCoordinates.symm.surjective.connectedSpace planeCoordinates.symm.continuous
    let : ConnectedSpace Q :=
      (OrbitSurface.projection_surjective Γ).connectedSpace (OrbitSurface.continuous_projection Γ)
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨π x,hxD⟩,?_⟩
    intro he
    have hFin := hComp.measure_lt_top (μ := OrbitSurface.area Γ)
    rw [he,closure_univ,hInfinite] at hFin
    exact (lt_irrefl _ hFin).elim
  exact ⟨D,hIncl.trans hBD,hU.connectedComponentIn,
    ⟨⟨π x,hxD⟩,isPreconnected_connectedComponentIn⟩,hComp,hxD,hFront,
    connected_component_smooth Γ U hU hSmooth (π x)⟩

/-- An infinite-area free discrete quotient has a smooth exhaustion of
its original metric surface based at any prescribed physical lift. -/
theorem actual_native_smooth_exhaustion
    (hSard : WP.External.Classical.ScalarPlanarSard) (x : ℍ)
    (hInfinite : OrbitSurface.area Γ univ = ⊤) :
    ∃ U : ℕ → Set Q,
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧ π x ∈ U n ∧
        (frontier (U n)).Nonempty ∧ HasNativeSmoothBoundary Γ (U n)) ∧
      (∀ n, closure (U n) ⊆ U (n+1)) ∧ (⋃ n, U n) = univ := by
  let Props (U : Set Q) := IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ π x ∈ U ∧
    (frontier U).Nonempty ∧ HasNativeSmoothBoundary Γ U
  have hStep (K : Set Q) (hK : IsCompact K) : ∃ U : Set Q, K ⊆ U ∧ Props U :=
    smooth_connected_around_compact Γ hSard x hInfinite K hK
  let make (K : Set Q) (hK : IsCompact K) : {U : Set Q // Props U} :=
    ⟨(hStep K hK).choose,(hStep K hK).choose_spec.2⟩
  have hMake (K : Set Q) (hK : IsCompact K) : K ⊆ (make K hK).val :=
    (hStep K hK).choose_spec.1
  let ballAt (n : ℕ) := closedBall (π x) (n : ℝ)
  have hBall (n : ℕ) : IsCompact (ballAt n) := isCompact_closedBall _ _
  let U : ℕ → {D : Set Q // Props D} := Nat.rec (make (ballAt 0) (hBall 0))
    (fun n D => make (closure D.val ∪ ballAt (n+1)) (D.property.2.2.1.union (hBall (n+1))))
  refine ⟨fun n => (U n).val,fun n => (U n).property,?_ ,?_⟩
  · intro n p hp
    exact hMake (closure (U n).val ∪ ballAt (n+1))
      ((U n).property.2.2.1.union (hBall (n+1))) (Or.inl hp)
  · apply subset_antisymm (subset_univ _)
    intro p _
    obtain ⟨n,hn⟩ := exists_nat_ge (dist p (π x))
    have hp : p ∈ ballAt (n+1) := mem_closedBall.mpr (hn.trans (by exact_mod_cast Nat.le_succ n))
    exact mem_iUnion.mpr ⟨n+1,hMake (closure (U n).val ∪ ballAt (n+1))
      ((U n).property.2.2.1.union (hBall (n+1))) (Or.inr hp)⟩

/-- A prescribed connected compact part of a positive region lies in one
smooth relatively compact domain whose closure keeps the same strict sign. -/
theorem exists_actual_native_smooth_connected_sign_domain
    (hSard : WP.External.Classical.ScalarPlanarSard)
    (f : Q → ℝ) (hf : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ f) (z : ℂ))
    (K : Set Q) (hK : IsCompact K) (hConn : IsConnected K)
    (hPos : ∀ q ∈ K, 0 < f q) :
    ∃ D : Set Q, K ⊆ D ∧ IsOpen D ∧ IsConnected D ∧ IsCompact (closure D) ∧
      closure D ⊆ {p | 0 < f p} ∧ HasNativeSmoothBoundary Γ D := by
  have hFCont := native_continuous_of_smooth_lift Γ f hf
  obtain ⟨q, hq, hMin⟩ := hK.exists_isMinOn hConn.nonempty hFCont.continuousOn
  let δ := f q
  have hδ : 0 < δ := hPos q hq
  obtain ⟨v, hv, hVSupport, hOne⟩ := compact_smooth_cutoff Γ K hK
  let ψ (s : ℝ) := Real.smoothTransition ((s - δ / 2) / (δ / 2))
  let w (p : Q) := v p * ψ (f p)
  have hψ : ContDiff ℝ (⊤ : ENat) ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hHalf : 0 < δ / 2 := half_pos hδ
  have hw (z : ℍ) : ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ w) (z : ℂ) := by
    have hO := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
    have hEq : realComplexLift Γ w =ᶠ[𝓝 (z : ℂ)] fun y =>
        realComplexLift Γ v y * ψ (realComplexLift Γ f y) := by
      filter_upwards [hO] with y hy
      let u : ℍ := ⟨y, hy⟩
      change realComplexLift Γ w (u : ℂ) =
        realComplexLift Γ v (u : ℂ) * ψ (realComplexLift Γ f (u : ℂ))
      simp only [realComplexLift_projection, w]
    exact ((hv z).mul (hψ.contDiffAt.comp (z : ℂ) (hf z))).congr_of_eventuallyEq hEq
  have hw1 (p : Q) (hp : p ∈ K) : 1 ≤ w p := by
    have hps : δ ≤ f p := hMin hp
    have hψ1 : ψ (f p) = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hHalf).mpr (by linarith only [hps]))
    simpa only [w, hψ1, mul_one] using hOne p hp
  have hwK : HasCompactSupport w := hVSupport.mul_right
  have hwSign : tsupport w ⊆ {p | δ / 2 ≤ f p} := by
    apply closure_minimal _ (isClosed_le continuous_const hFCont)
    intro p hp
    by_contra hp'
    have hn : ¬ δ / 2 ≤ f p := hp'
    have hψ0 : ψ (f p) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (lt_of_not_ge hn).le) hHalf.le)
    exact hp (by simp only [w, hψ0, mul_zero])
  obtain ⟨t, ht, hSmooth⟩ := regular_smooth_superlevel Γ hSard w hw
  let U := w ⁻¹' Ioi t
  have hU : IsOpen U := isOpen_Ioi.preimage (native_continuous_of_smooth_lift Γ w hw)
  have hKU : K ⊆ U := fun p hp => ht.2.trans_le (hw1 p hp)
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let D := connectedComponentIn U q
  have hqD : q ∈ D := mem_connectedComponentIn (hKU hq)
  have hKD : K ⊆ D := hConn.isPreconnected.subset_connectedComponentIn hq hKU
  have hDClosed : closure D ⊆ tsupport w := by
    apply closure_mono
    intro p hp
    have hpU : t < w p := connectedComponentIn_subset U q hp
    exact ne_of_gt (ht.1.trans hpU)
  refine ⟨D, hKD, hU.connectedComponentIn, ⟨⟨q,hqD⟩,isPreconnected_connectedComponentIn⟩,
    hwK.of_isClosed_subset isClosed_closure hDClosed, ?_,
    connected_component_smooth Γ U hU hSmooth q⟩
  intro p hp
  exact hHalf.trans_le (hwSign (hDClosed hp))

end WP.V5.Local.ConformalWitness.AnchoredHull
