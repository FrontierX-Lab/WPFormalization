import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartRadialMotion
import Mathlib.Topology.Order.Compact
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement
import Papers.WP.Proof.Geometry.ActualJordanDiskChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion
import Vendor.RiemannMapping.Biholomorphic

/-! Move a compact family inside an actual smooth disk chart into a
prescribed neighborhood of its center. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace WP.Spectral.RelativeGeodesic

/-- A compact portion of one smooth disk chart can be moved into any open
neighborhood of its center by one smooth ambient isotopy. -/
theorem exists_compact_chart_motion_into_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (e : PartialEquiv X ℂ) {radius : ℝ} (hRadius : 0 < radius)
    (hOpen : IsOpen e.source) (hTarget : e.target = ball (0 : ℂ) radius)
    (hSmoothChart : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e x)
    (hSmoothInvChart : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z)
    (K W : Set X) (hK : IsCompact K) (hKSub : K ⊆ e.source)
    (hW : IsOpen W) (hWCenter : e.symm 0 ∈ W) :
    ∃ (A : ℝ → X ≃ₜ X) (L : Set X),
      A 0 = Homeomorph.refl _ ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
        (fun p : ℝ × X => A p.1 p.2) ∧
      (∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (A t).symm) ∧
      IsCompact L ∧ L ⊆ e.source ∧ (∀ t x, x ∉ L → A t x = x) ∧
      (∀ t x, x ∈ e.source → A t x ∈ e.source) ∧ A 1 '' K ⊆ W := by
  let P : Set ℂ := insert 0 (e '' K)
  have hZero : (0 : ℂ) ∈ e.target := by
    rw [hTarget]
    exact mem_ball_self hRadius
  have hP : IsCompact P :=
    (hK.image_of_continuousOn fun x hx =>
      (hSmoothChart x (hKSub hx)).continuousAt.continuousWithinAt).insert 0
  have hPsub : P ⊆ e.target := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hz.symm ▸ hZero
    · exact e.map_source (hKSub hx)
  obtain ⟨z, hz, hMax⟩ := hP.exists_isMaxOn ⟨0, mem_insert _ _⟩ continuous_norm.continuousOn
  have hNorm : ‖z‖ < radius := by
    have hh := hPsub hz
    rwa [hTarget, mem_ball, dist_zero_right] at hh
  let inner := (‖z‖ + radius) / 2
  let outer := (inner + radius) / 2
  have hInner : 0 < inner := by
    dsimp only [inner]
    linarith [norm_nonneg z]
  have hInnerRadius : inner < radius := by dsimp only [inner]; linarith
  have hInnerOuter : inner < outer := by dsimp only [outer]; linarith
  have hOuter : outer < radius := by dsimp only [outer]; linarith
  have hCore (x : X) (hx : x ∈ K) : ‖e x‖ ≤ inner := by
    have hE : e x ∈ P := mem_insert_of_mem _ (mem_image_of_mem _ hx)
    have hMaxE := isMaxOn_iff.mp hMax _ hE
    dsimp only [inner]
    linarith
  obtain ⟨ε, hε, hTargetNear⟩ := Metric.mem_nhds_iff.mp
    ((hSmoothInvChart 0 hZero).continuousAt (hW.mem_nhds hWCenter))
  let scale := min 1 (ε / (2 * inner))
  have hScale : 0 < scale :=
    lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hInner))
  have hScaleLe : scale ≤ 1 := min_le_left _ _
  have hSmall : scale * inner < ε := by
    have hBound := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * inner))) hInner.le
    dsimp only [scale]
    calc
      min 1 (ε / (2 * inner)) * inner ≤ ε / (2 * inner) * inner := hBound
      _ = ε / 2 := by field_simp [hInner.ne']
      _ < ε := by linarith
  obtain ⟨A, F, L, hStart, hSmooth, hSmoothInv, hL, hLSub, hFix, _, _, hShrink, hInnerExact,
      hApply⟩ := exists_chart_radial_motion e hInner hInnerOuter hOuter hScale hScaleLe
    hOpen hTarget hSmoothChart hSmoothInvChart
  refine ⟨A, L, hStart, hSmooth, hSmoothInv, hL, hLSub, hFix, ?_, ?_⟩
  · intro t x hx
    rw [hApply t x hx]
    apply e.map_target
    rw [hTarget, mem_ball, dist_zero_right]
    apply (hShrink t (e x)).trans_lt
    have hEx := e.map_source hx
    rwa [hTarget, mem_ball, dist_zero_right] at hEx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hApply 1 x (hKSub hx)]
    apply hTargetNear
    rw [mem_ball, dist_zero_right, hInnerExact 1 _ (hCore x hx), Real.smoothTransition.one,
      mul_one, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hScale]
    exact (mul_le_mul_of_nonneg_left (hCore x hx) hScale.le).trans_lt hSmall


end WP.Spectral.RelativeGeodesic

/-! Move an entire compact null block into a physical Euclidean ball
inside its original injective lift. The chart can come from a conformal
parametrization of an enlarged Jordan carrier. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- In any smooth disk chart on an injectively projected lift, move the
whole compact original null block into one Euclidean ball. The original
upstairs points stay on that injected sheet throughout the ambient
motion and end in the exact ball. -/
theorem exists_initial_compact_lift_into_disk
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hProjection : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (e : PartialEquiv (OrbitSurface Γ) ℂ)
    (hSource : e.source = OrbitSurface.projection Γ '' Ω)
    (hTarget : e.target = ball (0 : ℂ) 1)
    (hSmoothChart : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e x)
    (hSmoothInvChart : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z)
    (K : Set ℍ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (A : CompactCutIsotopy Γ C) (center : ℍ) (radius chartRadius : ℝ),
      0 < radius ∧ radius < chartRadius ∧ radius < center.im ∧
      ((↑) ⁻¹' ball (center : ℂ) chartRadius : Set ℍ) ⊆ Ω ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval), ∀ z ∈ K, A.coverLift (t, z) ∈ Ω) ∧
      ∀ z ∈ K, (A.coverLift (1, z) : ℂ) ∈ ball (center : ℂ) radius := by
  let π := OrbitSurface.projection Γ
  have hπ := OrbitSurface.continuous_projection Γ
  have hπOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hOpen : IsOpen e.source := by rw [hSource]; exact hπOpen _ hΩ
  have hZero : (0 : ℂ) ∈ e.target := by rw [hTarget]; exact mem_ball_self zero_lt_one
  have hCenterMem : e.symm 0 ∈ π '' Ω := hSource ▸ e.map_target hZero
  obtain ⟨center, hCenter, hCenterProj⟩ := hCenterMem
  have hU : IsOpen ((↑) '' Ω : Set ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hΩ
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp
    (hU.mem_nhds (mem_image_of_mem ((↑) : ℍ → ℂ) hCenter))
  let radius := min ρ center.im / 2
  have hRadius : 0 < radius := half_pos (lt_min hρ center.im_pos)
  have hMin : 0 < min ρ center.im := lt_min hρ center.im_pos
  have hLt : radius < ρ := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hHeight : radius < center.im := (half_lt_self hMin).trans_le (min_le_right _ _)
  let V : Set ℍ := (↑) ⁻¹' ball (center : ℂ) radius
  have hBigΩ : ((↑) ⁻¹' ball (center : ℂ) ρ : Set ℍ) ⊆ Ω := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := hBall hz
    exact (UpperHalfPlane.coe_injective heq) ▸ hw
  have hVΩ : V ⊆ Ω := fun _ hz => hBigΩ (ball_subset_ball hLt.le hz)
  let W := π '' V
  have hW : IsOpen W := hπOpen _ (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  have hCenterW : e.symm 0 ∈ W := ⟨center, mem_ball_self hRadius, hCenterProj⟩
  have hKP : π '' K ⊆ e.source := by
    rw [hSource]
    exact image_mono hKΩ
  obtain ⟨Amap, L, hStart, hSmooth, hSmoothInv, hL, hLSub, hFix, hPreserve, hFinish⟩ :=
    exists_compact_chart_motion_into_open e zero_lt_one hOpen hTarget hSmoothChart hSmoothInvChart
      (π '' K) W (hK.image hπ) hKP hW hCenterW
  let A : CompactCutIsotopy Γ C := ⟨Amap, hStart, hSmooth, hSmoothInv,
    ⟨L, hL, hLSub.trans (hSource ▸ hInside), hFix⟩⟩
  let p := OpenPartialHomeomorph.ofContinuousOpen (hProjection.toPartialEquiv π Ω)
    hπ.continuousOn hπOpen hΩ
  have hPsource : p.source = Ω := rfl
  have hPtarget : p.target = π '' Ω := rfl
  have hPmap : (p : ℍ → OrbitSurface Γ) = π := rfl
  have hTrack (t : unitInterval) (z : ℍ) (hz : z ∈ K) : A.coverLift (t, z) ∈ Ω := by
    let base (u : unitInterval) := A.map u.val (π z)
    let path (u : unitInterval) := p.symm (base u)
    have hBase : Continuous base := A.smooth.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
    have hBaseSheet (u : unitInterval) : base u ∈ p.target := by
      rw [hPtarget, ← hSource]
      exact hPreserve u.val (π z) (hKP (mem_image_of_mem _ hz))
    have hPath : Continuous path := continuousOn_univ.mp
      (p.symm.continuousOn.comp hBase.continuousOn (fun u _ => hBaseSheet u))
    have hPath0 : path 0 = z := by
      have hInv := p.left_inv (hPsource.symm ▸ hKΩ hz)
      change p.symm (A.map 0 (π z)) = z
      rw [A.start]
      simpa only [Homeomorph.refl_apply, id_eq, hPmap] using hInv
    have hProj : π ∘ (fun u : unitInterval => A.coverLift (u, z)) = π ∘ path := by
      funext u
      change OrbitSurface.projection Γ (A.coverLift (u, z)) = π (p.symm (base u))
      rw [A.coverLift_projected]
      change base u = π (p.symm (base u))
      simpa only [hPmap] using (p.right_inv (hBaseSheet u)).symm
    have hEq : (fun u : unitInterval => A.coverLift (u, z)) = path :=
      (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
        (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hPath hProj 0
        ((A.coverLift_zero _).trans hPath0.symm)
    rw [congrFun hEq t, ← hPsource]
    exact p.map_target (hBaseSheet t)
  refine ⟨A, center, radius, ρ, hRadius, hLt, hHeight, hBigΩ, ?_, hTrack, ?_⟩
  · intro t x hx
    exact hFix t x (fun h => hx ((hSource ▸ hLSub) h))
  · intro z hz
    obtain ⟨w, hw, heq⟩ := hFinish ⟨π z, mem_image_of_mem _ hz, rfl⟩
    have hSame : A.coverLift (1, z) = w :=
      hProjection (hTrack 1 z hz) (hVΩ hw)
        ((A.coverLift_projected 1 z).trans heq.symm)
    rw [hSame]
    exact hw


end WP.Spectral.RelativeGeodesic

/-! Initial placement of an original compact null block from its actual
Jordan carrier. Choose a simply connected open enlargement on the
injected sheet and use the proved conformal disk chart there. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Spectral.RelativeGeodesic (exists_open_projection_injOn_of_compact)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

local notation "unitDisk" => closedBall (0 : ℂ) 1

/-- An open neighborhood of the closed unit disk contains a slightly
larger open round disk. Compactness provides a common dilation factor. -/
private theorem exists_larger_ball {D : Set ℂ} (hD : IsOpen D) (hDisk : unitDisk ⊆ D) :
    ∃ r : ℝ, 1 < r ∧ ball (0 : ℂ) r ⊆ D := by
  let S : Set (ℝ × ℂ) := {p | p.1 • p.2 ∈ D}
  have hS : IsOpen S := hD.preimage (continuous_fst.smul continuous_snd)
  have hInto : ({1} : Set ℝ) ×ˢ unitDisk ⊆ S := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    change t • z ∈ D
    rcases Set.mem_singleton_iff.mp ht with rfl
    simpa only [one_smul] using hDisk hz
  obtain ⟨I, V, hI, _, hOne, hV, hProduct⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hS hInto
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (hOne (mem_singleton 1)))
  let r := 1 + ε / 2
  have hr : 1 < r := by dsimp only [r]; linarith
  have hrPos : 0 < r := zero_lt_one.trans hr
  have hrI : r ∈ I := by
    apply hBall
    rw [mem_ball, Real.dist_eq, show r - 1 = ε / 2 by dsimp [r]; ring,
      abs_of_pos (half_pos hε)]
    linarith
  refine ⟨r, hr, ?_⟩
  intro z hz
  let w : ℂ := r⁻¹ • z
  have hw : w ∈ unitDisk := by
    rw [mem_closedBall, dist_zero_right]
    change ‖r⁻¹ • z‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrPos)]
    have hNorm : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
    calc
      r⁻¹ * ‖z‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hNorm.le (inv_nonneg.mpr hrPos.le)
      _ = 1 := inv_mul_cancel₀ hrPos.ne'
  have hR : (r, w) ∈ S := hProduct ⟨hrI, hV hw⟩
  change r • w ∈ D at hR
  simpa only [w, smul_smul, mul_inv_cancel₀ hrPos.ne', one_smul] using hR

/-- An original null block carried by an injectively projected Jordan
disk can be placed in a small Euclidean ball. The ambient motion and
the original upstairs trajectories stay inside the prescribed relative
open region, independently of the other disjoint terminal blocks. -/
theorem exists_initial_charted_null_block_motion (e : ℂ ≃ₜ ℍ)
    (hInj : InjOn (OrbitSurface.projection Γ) (e '' unitDisk))
    (O : Set (OrbitSurface Γ)) (hO : IsOpen O) (hOInside : O ⊆ interior (imageDomain Γ C))
    (hKsub : OrbitSurface.projection Γ '' (e '' unitDisk) ⊆ O) :
    ∃ (A : CompactCutIsotopy Γ C) (center : ℍ) (radius chartRadius : ℝ),
      0 < radius ∧ radius < chartRadius ∧ radius < center.im ∧
      InjOn (OrbitSurface.projection Γ) ((↑) ⁻¹' ball (center : ℂ) chartRadius : Set ℍ) ∧
      OrbitSurface.projection Γ '' ((↑) ⁻¹' ball (center : ℂ) chartRadius : Set ℍ) ⊆ O ∧
      (∀ t x, x ∉ O → A.map t x = x) ∧
      (∀ t : unitInterval, ∀ z ∈ e '' unitDisk,
        OrbitSurface.projection Γ (A.coverLift (t, z)) ∈ O) ∧
      ∀ z ∈ e '' unitDisk, (A.coverLift (1, z) : ℂ) ∈ ball (center : ℂ) radius := by
  let π := OrbitSurface.projection Γ
  let K := e '' unitDisk
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  obtain ⟨V, hV, hKV, hVInj⟩ := exists_open_projection_injOn_of_compact Γ K hK hInj
  let D : Set ℂ := e ⁻¹' (V ∩ π ⁻¹' O)
  have hD : IsOpen D :=
    (hV.inter (hO.preimage (OrbitSurface.continuous_projection Γ))).preimage e.continuous
  have hDsub : unitDisk ⊆ D := fun z hz =>
    ⟨hKV (mem_image_of_mem _ hz), hKsub (mem_image_of_mem _ (mem_image_of_mem _ hz))⟩
  obtain ⟨r, hr, hBall⟩ := exists_larger_ball hD hDsub
  let Ω := e '' ball (0 : ℂ) r
  have hΩ : IsOpen Ω := e.isOpenMap _ isOpen_ball
  have hKΩ : K ⊆ Ω := image_mono (closedBall_subset_ball hr)
  have hΩV : Ω ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hBall hz).1
  have hΩO : π '' Ω ⊆ O := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hBall hz).2
  have hrPos : 0 < r := zero_lt_one.trans hr
  let : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hrPos⟩
  have hBallSimply : IsSimplyConnected (ball (0 : ℂ) r) := by
    change SimplyConnectedSpace (ball (0 : ℂ) r)
    infer_instance
  have hSimply : IsSimplyConnected Ω := e.isSimplyConnected_image.mpr hBallSimply
  have hΩInj := hVInj.mono hΩV
  obtain ⟨p, hpSource, hpTarget, hpSmooth, hpInvSmooth⟩ :=
    OrbitSurface.exists_smooth_unit_disk_chart_of_injOn_projection Γ Ω hΩ hSimply hΩInj
  obtain ⟨A, center, radius, chartRadius, hRadius, hChartRadius, hHeight, hBig, hFix, hTrack, hAt⟩ :=
    exists_initial_compact_lift_into_disk Ω hΩ hΩInj (hΩO.trans hOInside) p.toPartialEquiv
      hpSource hpTarget hpSmooth hpInvSmooth K hK hKΩ
  exact ⟨A, center, radius, chartRadius, hRadius, hChartRadius, hHeight,
    hΩInj.mono hBig, (image_mono hBig).trans hΩO,
    fun t x hx => hFix t x (fun h => hx (hΩO h)),
    fun t z hz => hΩO (mem_image_of_mem _ (hTrack t z hz)), hAt⟩



/-- The compact original null blocks can all be placed at once in
their respective small physical disks. The joint motion follows the
chosen local upstairs paths and fixes the complement of the given
disjoint regions at every time. -/
theorem exists_joint_initial_charted_null_block_motion {ι : Type*} [Finite ι]
    (e : ι → ℂ ≃ₜ ℍ) (O : ι → Set (OrbitSurface Γ))
    (hOpen : ∀ i, IsOpen (O i)) (hInside : ∀ i, O i ⊆ interior (imageDomain Γ C))
    (hDisj : Pairwise (Disjoint on O))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (e i '' unitDisk))
    (hKsub : ∀ i, OrbitSurface.projection Γ '' (e i '' unitDisk) ⊆ O i) :
    ∃ (A : CompactCutIsotopy Γ C) (center : ι → ℍ) (radius chartRadius : ι → ℝ),
      (∀ t x, (∀ i, x ∉ O i) → A.map t x = x) ∧
      ∀ i,
        0 < radius i ∧ radius i < chartRadius i ∧ radius i < (center i).im ∧
        InjOn (OrbitSurface.projection Γ) ((↑) ⁻¹' ball (center i : ℂ) (chartRadius i) : Set ℍ) ∧
        OrbitSurface.projection Γ '' ((↑) ⁻¹' ball (center i : ℂ) (chartRadius i) : Set ℍ) ⊆ O i ∧
        (∀ t : unitInterval, ∀ z ∈ e i '' unitDisk,
          OrbitSurface.projection Γ (A.coverLift (t, z)) ∈ O i) ∧
        ∀ z ∈ e i '' unitDisk,
          (A.coverLift (1, z) : ℂ) ∈ ball (center i : ℂ) (radius i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose B center radius chartRadius hRadius hBound hHeight hChart hChartSub hFix hTrack hEnd using
    fun i => exists_initial_charted_null_block_motion (e i) (hInj i) (O i) (hOpen i) (hInside i)
      (hKsub i)
  have hDisj' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint O := by
    intro i _ j _ hij
    exact hDisj hij
  obtain ⟨A, hMap, hOutside⟩ := exists_joint_cut_isotopy (Finset.univ : Finset ι) O B hDisj'
    (fun i _ => hFix i)
  refine ⟨A, center, radius, chartRadius, fun t x hx => hOutside t x (fun i _ => hx i), ?_⟩
  intro i
  have hLift (z : ℍ) (hz : z ∈ e i '' unitDisk) (t : unitInterval) :
      A.coverLift (t, z) = (B i).coverLift (t, z) :=
    A.coverLift_eq_of_motion_eq (B i) z
      (fun u => hMap i (Finset.mem_univ i) u.val _ (hKsub i (mem_image_of_mem _ hz))) t
  refine ⟨hRadius i, hBound i, hHeight i, hChart i, hChartSub i, ?_, ?_⟩
  · intro t z hz
    rw [hLift z hz t]
    exact hTrack i t z hz
  · intro z hz
    rw [hLift z hz 1]
    exact hEnd i z hz


end WP.Spectral.RelativeGeodesic
