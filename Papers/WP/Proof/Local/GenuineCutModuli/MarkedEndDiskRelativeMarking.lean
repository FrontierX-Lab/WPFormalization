import Papers.WP.Proof.Local.GenuineCutModuli.MarkedChartDiskIsotopy
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedDisjointSupportIsotopies
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskRadius

/-! The original marked cusp disk correction retains the full relative
isotopy class of an arbitrary given marking on the complement. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 850000

open Set Function Filter Metric Topology
open scoped unitInterval

namespace WP.Topology.RelativeHomeomorphGerm

open WP.Topology.SurfaceMarkedPointMotion WP.Topology.PlanarDiskCollarGerm

/-- An actual family of supported homeomorphisms fixing the individually
named centers, with a jointly continuous inverse family. -/
structure MarkedCenterIsotopy {X ι : Type*} [TopologicalSpace X] (centers : ι → X) where
  motion : I → X ≃ₜ X
  initial : motion 0 = Homeomorph.refl X
  continuous_motion : Continuous (fun z : I × X => motion z.1 z.2)
  continuous_inverse : Continuous (fun z : I × X => (motion z.1).symm z.2)
  fixed_centers : ∀ t i, motion t (centers i) = centers i

section FiniteMarkedDisks

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
  (p : ι → OpenPartialHomeomorph ℂ X) (R : ℝ) (hR : 0 < R)
  (hP : ∀ i, closedBall (0 : ℂ) R ⊆ (p i).source)
  (hDis : Pairwise fun i j => Disjoint
    (p i '' closedBall (0 : ℂ) R) (p j '' closedBall (0 : ℂ) R))

local notation "A" i:max => p i '' closedBall (0 : ℂ) R
local notation "c" i:max => p i 0

include hR hP hDis in
private theorem exists_marked_disk_isotopy_family
    (G : ι → X ≃ₜ X) (hG : ∀ i, EqOn (G i) id (A i)ᶜ)
    (hCenter : ∀ i, G i (c i) = c i) :
    ∃ J : MarkedCenterIsotopy (fun i => c i), ∀ i, EqOn (J.motion 1) (G i) (A i) := by
  choose H h₀ h₁ hC hI hZ hOut using fun i =>
    exists_marked_chart_disk_supported_isotopy (p i) R hR (hP i) (G i) (hG i) (hCenter i)
  obtain ⟨J,hJ,hJi,hJOut,hJIn⟩ := exists_family_matching_disjoint_supports (fun i => A i)
    H hDis hOut hC hI
  have hZ' (i : ι) : c i ∈ A i := ⟨0,mem_closedBall_self hR.le,rfl⟩
  refine ⟨⟨J,?_,hJ,hJi,fun t i => (hJIn i t (hZ' i)).trans (hZ i t)⟩,fun i x hx => ?_⟩
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [hJIn i 0 hi,h₀ i]
    · exact hJOut 0 hx
  · exact (hJIn i 1 hx).trans (congrArg (fun H : X ≃ₜ X => H x) (h₁ i))

include hR hP hDis in
/-- The given marking can be corrected on all of the original fixed-radius
disks at once. Both corrections are isotopies fixing all original centers.
The resulting original chart formula records the exact angular sign
and fixes the radius on the whole disk. -/
theorem exists_marked_end_disk_relative_marking
    (a : ℝ) (ha : 0 < a) (haR : a < R)
    (f : X ≃ₜ X) (hf : ∀ i, f (c i) = c i) :
    ∃ (L M : MarkedCenterIsotopy (fun i => c i)) (s : ι → ℤ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i (z : ℂ), z ∈ closedBall (0 : ℂ) a →
        ((L.motion 1).trans ((f.trans (M.motion 1)).trans (L.motion 1).symm)) (p i z) =
          p i (signMap (s i) 0 z) := by
  classical
  let U (i : ι) := p i '' ball (0 : ℂ) R
  have hUA (i : ι) : U i ⊆ A i := image_mono ball_subset_closedBall
  have hU (i : ι) : IsOpen (U i) :=
    ((p i).isOpen_image_iff_of_subset_source (ball_subset_closedBall.trans (hP i))).mpr isOpen_ball
  have hP0 (i : ι) : 0 ∈ (p i).source := hP i (mem_closedBall_self hR.le)
  have hU0 (i : ι) : c i ∈ U i := ⟨0,mem_ball_self hR,rfl⟩
  choose G K s _ hKG hFix hSign hNear using fun i =>
    exists_compact_change_matching_signed_end_germ (p i) (p i) f (U i) (hU i)
      (hP0 i) (hP0 i) (hf i) (hU0 i)
  have hGO (i : ι) : EqOn (G i) id (A i)ᶜ :=
    (hFix i).mono (compl_subset_compl.mpr ((hKG i).trans (hUA i)))
  have hg0 (i : ι) : G i (c i) = c i := by
    have h := Filter.EventuallyEq.eq_of_nhds (hNear i)
    have hZero : signMap (s i) 0 0 = 0 := norm_eq_zero.mp (by rw [signMap_norm,norm_zero])
    rw [hf i,hZero] at h
    exact h
  obtain ⟨M,hM⟩ := exists_marked_disk_isotopy_family p R hR hP hDis G hGO hg0
  have hNearM (i : ι) : ∀ᶠ z in 𝓝 (0 : ℂ),
      M.motion 1 (f (p i z)) = p i (signMap (s i) 0 z) := by
    have hC : ContinuousAt (fun z => f (p i z)) 0 :=
      f.continuous.continuousAt.comp ((p i).continuousAt (hP0 i))
    have hI : ∀ᶠ z in 𝓝 (0 : ℂ), f (p i z) ∈ U i :=
      hC.eventually ((hU i).mem_nhds (show f (c i) ∈ U i from (hf i).symm ▸ hU0 i))
    filter_upwards [hI,hNear i] with z hz hh
    exact (hM i (hUA i hz)).trans hh
  obtain ⟨ε,hε,hNearAll⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hNearM)
  let b := min a ε / 2
  have hb : 0 < b := half_pos (lt_min ha hε)
  have hbA : b < a := (half_lt_self (lt_min ha hε)).trans_le (min_le_left _ _)
  have hbE : b < ε := (half_lt_self (lt_min ha hε)).trans_le (min_le_right _ _)
  let radial := markedDiskRadiusHomeomorph a b R ha hb haR (hbA.trans haR)
  have hRfix : EqOn radial id (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    exact markedDiskRadiusHomeomorph_eq_of_ge a b R ha hb haR (hbA.trans haR) z
      (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))).le
  choose R₀ hR₀ hFormula using fun i => exists_chart_supported_homeomorph (p i).symm radial _
    (isCompact_closedBall (0 : ℂ) R) (hP i) hRfix
  have hRlocal (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) a) :
      R₀ i (p i z) = p i ((b/a) • z) := by
    have hZ := hP i (closedBall_subset_closedBall haR.le hz)
    rw [hFormula i _ ((p i).map_source hZ),(p i).left_inv hZ,OpenPartialHomeomorph.symm_symm]
    exact congrArg (p i) (markedDiskRadiusHomeomorph_apply_of_mem_closedBall a b R
      ha hb haR (hbA.trans haR) hz)
  have hRcenter (i : ι) : R₀ i (c i) = c i := by
    rw [hRlocal i 0 (mem_closedBall_self ha.le),smul_zero]
  obtain ⟨L,hL⟩ := exists_marked_disk_isotopy_family p R hR hP hDis R₀ hR₀ hRcenter
  have hLlocal (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) a) :
      L.motion 1 (p i z) = p i ((b/a) • z) :=
    (hL i ⟨z,closedBall_subset_closedBall haR.le hz,rfl⟩).trans (hRlocal i z hz)
  refine ⟨L,M,s,hSign,fun i z hz => ?_⟩
  have hbz : (b/a) • z ∈ closedBall (0 : ℂ) b := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (div_nonneg hb.le ha.le)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (div_nonneg hb.le ha.le)).trans_eq
      (div_mul_cancel₀ _ ha.ne')
  have hW : signMap (s i) 0 z ∈ closedBall (0 : ℂ) a := by
    simpa only [mem_closedBall_zero_iff,signMap_norm] using hz
  change (L.motion 1).symm (M.motion 1 (f (L.motion 1 (p i z)))) = _
  rw [hLlocal i z hz, hNearAll (closedBall_subset_ball hbE hbz) i,signMap_smul,
    ← hLlocal i _ hW,(L.motion 1).symm_apply_apply]

end FiniteMarkedDisks
end WP.Topology.RelativeHomeomorphGerm
