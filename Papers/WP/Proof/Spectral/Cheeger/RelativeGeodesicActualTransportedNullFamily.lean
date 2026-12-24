import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNullBlockCompression
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNullScales
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTransportedNullLength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTransportedNullSupports

/-! The original finite null family contracts in source charts before
any prescribed sequence of essential ambient motions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
open Filter Function Metric MeasureTheory Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- The original null loops have exact contractible terminal data under
the successive full motions, while the initial null placement and the
source contractions fix every original non-null lift. -/
theorem exists_actual_transported_null_family {n : ℕ} (f : Fin n → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (E : ℕ → CompactCutIsotopy Γ C) :
    let I := {i // basedClass (closedPieceLoopInOrbit (f i)) = 1}
    ∃ (base : CompactCutIsotopy Γ C) (N : ℕ → CompactCutIsotopy Γ C) (disks : ℕ → Set X)
      (tr : I → StraighteningTrace) (terminal : ℕ → I → LiftedCurve),
      (∀ k, IsClosed (disks k)) ∧ Antitone disks ∧ (⋂ k, disks k).Finite ∧
      (∀ a k, a ≤ k → ∀ x ∉ disks a, ((N k).restrict 1).symm x = ((N a).restrict 1).symm x) ∧
      (∀ i, basedClass (closedPieceLoopInOrbit (f i)) ≠ 1 → ∀ k (t : unitInterval) p,
        π p = ((f i).map t).val → (base.followedBy (N k)).coverLift (1,p) = p) ∧
      (∀ i r s, (tr i).coordinatePoint r s = (tr i).coordinatePoint r (s+(tr i).initialCurve.displacement)) ∧
      (∀ i (t : unitInterval), π ((tr i).initialPoint t.val) = ((f i).map t).val) ∧
      (∀ k i, (tr i).IsTerminalCurve k (terminal k i)) ∧
      (∀ k i (t : unitInterval), ((base.followedBy (N k)).followedBy (E k)).coverLift
        (1,(tr i).initialPoint t.val) = (tr i).curvePoint (terminal k i) t.val) ∧
      ∀ k i (t : unitInterval), ∃ x : X, x ∈ disks k ∧
        ((E k).restrict 1 x).val = π ((tr i).curvePoint (terminal k i) t.val) := by
  classical
  let g := fun i => closedPieceLoopInOrbit (f i)
  let I := {i // basedClass (g i) = 1}
  have hSimple (i : Fin n) : (g i).Simple := fun _ ha _ hb he => (hCurves i).1 ha hb (Subtype.ext he)
  have hInside (i : Fin n) : (g i).trace ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨t,rfl⟩
    exact (hCurves i).2.2 (mem_range_self t)
  have hDis : Pairwise (fun i j => Disjoint (g i).trace (g j).trace) := by
    intro i j hij
    change Disjoint (range (Subtype.val ∘ (f i).map)) (range (Subtype.val ∘ (f j).map))
    rw [range_comp,range_comp,disjoint_image_iff Subtype.val_injective]
    exact hDisj hij
  obtain ⟨base,M,block,center,radius,chartRadius,hRadius,hChart,hChartInside,hChartPair,hChartFix,hBase,hPlace⟩ :=
    exists_initial_actual_null_block_placement_avoiding_essential Δ F z hz g hSimple hInside hDis
  choose L hL hDisc using hPlace
  choose q hq hPeriodic hParam using fun i : I =>
    exists_smooth_periodic_extension_of_closed_lift (f i.val) (hCurves i.val).2.1 (L i) (hL i)
  let p (i : I) (t : ℝ) := base.coverLift (1,q i t)
  have hp (i : I) : ContDiff ℝ ∞ (fun t => (p i t : ℂ)) := base.smooth_endpoint_coverLift _ (hq i)
  have hpPer (i : I) : Periodic (p i) 1 := fun t => congrArg (fun x => base.coverLift (1,x)) (hPeriodic i t)
  have hQClosed (i : I) : q i 0 = q i 1 := by simpa only [zero_add] using (hPeriodic i 0).symm
  have hPClosed (i : I) : p i 0 = p i 1 := by simpa only [zero_add] using (hpPer i 0).symm
  have hPDisk (i : I) (t : ℝ) : (p i t : ℂ) ∈ ball (center (block i) : ℂ) (radius (block i)) := by
    let s : unitInterval := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    have hs : p i s.val = p i t := by
      simpa only [s,Int.fract,mul_one] using (hpPer i).sub_int_mul_eq (⌊t⌋) (x := t)
    rw [← hs]
    change (base.coverLift (1,q i s.val) : ℂ) ∈ _
    rw [hParam]
    exact hDisc i s
  let ε (k : ℕ) := 1 / ((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := one_div_pos.mpr (by positivity)
  choose bound hBound _ hLengths using fun k (i : I) =>
    exists_short_transported_disk_log_height_curve (E k) (center (block i)) (p i) (hp i)
      (hPClosed i) (ε k) (hε k)
  obtain ⟨u,hu0,huPos,huAnti,huZero,huBound⟩ := exists_antitone_null_disk_scales bound hBound
  let chart (j : M) := π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)
  let region (j : M) (k : ℕ) := π '' ((↑) ⁻¹' closedBall (center j : ℂ) ((u k).val * radius j) : Set ℍ)
  let members (j : M) := {i : I // block i = j}
  let e (j : M) : Fin (Fintype.card (members j)) ≃ members j := (Fintype.equivFin _).symm
  let idx (i : I) : Fin (Fintype.card (members (block i))) := (e (block i)).symm ⟨i,rfl⟩
  have hIdx (i : I) : (e (block i) (idx i)).val = i :=
    congrArg Subtype.val ((e (block i)).apply_symm_apply ⟨i,rfl⟩)
  let P (j : M) (i : Fin (Fintype.card (members j))) : C(ℝ,ℍ) :=
    ⟨p (e j i).val,UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hp (e j i).val).continuous⟩
  have hD (j : M) (i : Fin (Fintype.card (members j))) (t : ℝ) :
      (P j i t : ℂ) ∈ ball (center j : ℂ) (radius j) := by
    have he : block (e j i).val = j := (e j i).property
    change (p (e j i).val t : ℂ) ∈ ball (center j : ℂ) (radius j)
    have hm := hPDisk (e j i).val t
    rw [he] at hm
    exact hm
  have hBlock (j : M) := exists_ambient_disk_compression_sequence_explicit Γ («C» := C)
    (center j) (radius j) (chartRadius j) (hRadius j).1 (hRadius j).2.1 (hRadius j).2.2
    (hChart j) (hChartInside j) u huPos huAnti huZero (P j)
    (fun i => hpPer (e j i).val) (hD j)
  choose Q B hQ hClosed hAnti hLimit hIn hB hStep using hBlock
  have hRegChart (j : M) (k : ℕ) : region j k ⊆ chart j := by
    apply image_mono
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt
      ((mul_le_of_le_one_left (hRadius j).1.le (u k).property.2).trans_lt (hRadius j).2.1))
  have hRegionPair (k : ℕ) : (univ : Set M).PairwiseDisjoint (fun j => region j k) := by
    intro j _ l _ h
    exact (hChartPair h).mono (hRegChart j k) (hRegChart l k)
  have hJoint (k : ℕ) := exists_joint_cut_isotopy_with_lifts (Finset.univ : Finset M) (fun j => region j k)
    (fun j => B j k) (by simpa using hRegionPair k) (fun j _ => hB j k)
  choose step hJointLift hJointFix using hJoint
  let idMotion : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
  let N (k : ℕ) := idMotion.iterate step (k+1)
  let W (k : ℕ) (j : M) : Set X := Subtype.val ⁻¹' region j k
  let disks (k : ℕ) : Set X := ⋃ j, W (k+1) j
  have hDisksAnti : Antitone disks := fun a k hak =>
    iUnion_mono fun j => preimage_mono (hAnti j (Nat.succ_le_succ hak))
  have hDisksClosed (k : ℕ) : IsClosed (disks k) :=
    isClosed_iUnion_of_finite (fun j => (hClosed j (k+1)).preimage continuous_subtype_val)
  have hCenter (j : M) : π (center j) ∈ imageDomain Γ C :=
    interior_subset (hChartInside j ⟨center j,mem_ball_self ((hRadius j).1.trans (hRadius j).2.1),rfl⟩)
  let pts (j : M) : X := ⟨π (center j),hCenter j⟩
  have hDisksFinite : (⋂ k, disks k).Finite := by
    apply (finite_range pts).subset
    rw [show (⋂ k, disks k) = ⋃ j, ⋂ k, W (k+1) j from
      Set.iInter_iUnion_of_antitone (fun j a b hab => preimage_mono (hAnti j (Nat.succ_le_succ hab)))]
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    refine ⟨j,Subtype.ext ?_⟩
    have h : x.val ∈ ⋂ k, region j k := by
      apply mem_iInter.mpr
      intro k
      exact hAnti j (Nat.le_succ k) (mem_iInter.mp hj k)
    rw [hLimit j,mem_singleton_iff] at h
    exact h.symm
  have hStepFix (k : ℕ) (x : X) (hx : x ∉ ⋃ j, W k j) (t : ℝ) :
      (step k).restrict t x = x := hJointFix k t x (fun j _ hj => hx (mem_iUnion.mpr ⟨j,hj⟩))
  have hDisksInv := inverse_stable_outside_shrinking_homeomorph_motion
    (fun k => (N k).restrict 1) (fun k => (step (k+1)).restrict 1) disks (fun _ _ => rfl)
    hDisksAnti (fun k x hx => hStepFix (k+1) x hx 1)
  have hNonNull (i : Fin n) (hi : basedClass (g i) ≠ 1) (t : unitInterval)
      (v : ℍ) (hv : π v = ((f i).map t).val) (k : ℕ) :
      (base.followedBy (N k)).coverLift (1,v) = v := by
    have hMember : π v ∈ (g i).trace := ⟨t,hv.symm⟩
    have hBaseLift : base.coverLift (1,v) = v := base.coverLift_eq_self_of_projected_fixed v
      (fun s => hBase i hi s.val _ hMember) 1
    have hStepLift (k : ℕ) : (step k).coverLift (1,v) = v := by
      apply (step k).coverLift_eq_self_of_projected_fixed
      intro t'
      have h := hStepFix k ((f i).map t) (fun hh => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        exact disjoint_left.mp (hChartFix j i hi) (hRegChart j k hj) (hv ▸ hMember)) t'.val
      rw [hv]
      exact congrArg Subtype.val h
    have hN (l : ℕ) : (idMotion.iterate step l).coverLift (1,v) = v := by
      induction l with
      | zero => exact idMotion.coverLift_eq_self_of_projected_fixed v (fun _ => rfl) 1
      | succ l ih => rw [CompactCutIsotopy.iterate,CompactCutIsotopy.coverLift_followedBy,ih,hStepLift]
    rw [CompactCutIsotopy.coverLift_followedBy,hBaseLift,hN (k+1)]
  have hScaled (i : I) (l : ℕ) (t : ℝ) :
      diskScaledLift (center (block i)) (p i) ((hp i).of_le (by simp)) (hPClosed i) (u l) t =
        Q (block i) l (idx i) t := by
    apply UpperHalfPlane.ext
    rw [diskScaledLift_coe,hQ]
    change _ = (center (block i) : ℂ) + ((u l).val : ℂ) * ((p (e (block i) (idx i)).val t : ℂ) - center (block i))
    rw [hIdx]
  have hMotion (i : I) (t : ℝ) (l : ℕ) :
      (idMotion.iterate step l).coverLift (1,p i t) = Q (block i) l (idx i) t := by
    apply idMotion.iterated_lift_endpoint step (p i t) (fun l => Q (block i) l (idx i) t)
    · rw [idMotion.coverLift_eq_self_of_projected_fixed (p i t) (fun _ => rfl) 1,← hScaled]
      apply UpperHalfPlane.ext
      rw [diskScaledLift_coe,hu0]
      simp only [Complex.ofReal_one,one_mul,add_sub_cancel]
    · intro l
      rw [hJointLift l (block i) (Finset.mem_univ _) _ (hIn (block i) l (idx i) t) 1,hStep]
  let unity : Icc (0 : ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let initial (i : I) := diskShrinkCurve (center (block i)) (q i) ((hq i).of_le (by simp)) (hQClosed i) unity
  let terminal (k : ℕ) (i : I) := transportedDiskLogHeightCurve (E k) (center (block i)) (p i)
    (hp i) (hPClosed i) (u (k+1))
  have hInitClosed (i : I) : (initial i).displacement = 0 := diskShrinkCurve_displacement _ _ _ _ _
  have hTerminalClosed (k : ℕ) (i : I) : (terminal k i).displacement = 0 :=
    transportedDiskLogHeightCurve_closed (E k) _ _ _ _ _
  have hSmall (i : I) : Tendsto (fun k => ∫ t in (0 : ℝ)..1, (terminal k i).logHeightSpeed t) atTop (𝓝 0) :=
    squeeze_zero (fun k => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _))
      (fun k => hLengths k i _ (huBound k i)) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let tr (i : I) := StraighteningTrace.contractible (initial i) (fun k => terminal k i) (hInitClosed i)
    (fun k => hTerminalClosed k i) (hSmall i)
  have hInit (i : I) (t : ℝ) : (tr i).initialPoint t = q i t := by
    apply UpperHalfPlane.ext
    change (logHeightPoint ((initial i).radial t) ((initial i).longitudinal t) : ℂ) = _
    rw [diskShrinkCurve_point]
    simp only [unity,Complex.ofReal_one,one_mul,add_sub_cancel]
  have hTerm (k : ℕ) (i : I) (t : ℝ) : (tr i).curvePoint (terminal k i) t =
      (E k).coverLift (1,Q (block i) (k+1) (idx i) t) := by
    change logHeightPoint ((terminal k i).radial t) ((terminal k i).longitudinal t) = _
    rw [transportedDiskLogHeightCurve_point,hScaled]
  refine ⟨base,N,disks,tr,terminal,hDisksClosed,hDisksAnti,hDisksFinite,hDisksInv,?_,?_,?_,?_,?_,?_⟩
  · intro i hi k t v hv
    exact hNonNull i hi t v hv k
  · intro i r s
    change logHeightPoint r s = logHeightPoint r (s + (initial i).displacement)
    rw [hInitClosed,add_zero]
  · intro i t
    rw [hInit,hParam,hL]
    rfl
  · exact fun _ _ => rfl
  · intro k i t
    rw [CompactCutIsotopy.coverLift_followedBy,CompactCutIsotopy.coverLift_followedBy,hInit,hTerm]
    exact congrArg (fun w => (E k).coverLift (1,w)) (hMotion i t.val (k+1))
  · intro k i t
    let v := Q (block i) (k+1) (idx i) t.val
    have hv : π v ∈ region (block i) (k+1) := hIn _ _ _ _
    let x : X := ⟨π v,interior_subset (hChartInside (block i) (hRegChart _ _ hv))⟩
    refine ⟨x,mem_iUnion.mpr ⟨block i,hv⟩,?_⟩
    rw [hTerm]
    exact ((E k).coverLift_projected 1 v).symm

end WP.Spectral.RelativeGeodesic
