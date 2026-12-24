import Papers.WP.Proof.Topology.PlanarChartDisk
import Papers.WP.Proof.Topology.PlanarMarkedJordanChange

/-! A pair of actual round plane frames with the same labelled
inside and outside partition admits a compactly supported comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function Metric Topology
open scoped Pointwise
namespace WP.Topology.PlanarMarkedJordanChange

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarChartDisk WP.Topology.PlanarJordanBridge

private abbrev fullPlane := (univ : Set ℂ)
private def fullFrame (A : ℂ ≃ₜ ℂ) (z : fullPlane) : ℂ := A z.val
private theorem fullFrame_open (A : ℂ ≃ₜ ℂ) : IsOpenEmbedding (fullFrame A) :=
  A.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal

private def wholeFrameDisk (A : ℂ ≃ₜ ℂ) :=
  chartDisk isOpen_univ (fullFrame A) (fullFrame_open A) 1 zero_lt_one (subset_univ _)

private theorem wholeFrameDisk_range (A : ℂ ≃ₜ ℂ) :
    range (wholeFrameDisk A).map = A '' closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨⟨w,hw⟩,rfl⟩
    exact ⟨w,hw,by change A w = A ((1 : ℝ) • w); rw [one_smul]⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,by change A ((1 : ℝ) • w) = A w; rw [one_smul]⟩

private theorem disk_boundary_of_framed_image {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (A : ℂ ≃ₜ ℂ) (h : range D.map = A '' closedBall (0 : ℂ) 1) :
    f.trace = A '' sphere (0 : ℂ) 1 := by
  rw [←D.frontier_eq,h,←A.image_frontier,frontier_closedBall _ one_ne_zero]

private theorem disk_inside_of_framed_image {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (A : ℂ ≃ₜ ℂ) (h : range D.map = A '' closedBall (0 : ℂ) 1) (z : ℂ) :
    z ∈ interior (range D.map) ↔ ‖A.symm z‖ < 1 := by
  rw [h,←A.image_interior,interior_closedBall _ one_ne_zero,←show A (A.symm z) = z from A.apply_symm_apply z,
    A.injective.mem_set_image,mem_ball_zero_iff,A.symm_apply_apply]

private theorem closedLoop_range_circleMap (f : ClosedLoop ℂ) :
    range f.circleMap = f.trace := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := Quot.exists_rep a
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨Quot.mk _ t,rfl⟩

/-- The compactly supported Jordan comparison applies directly to
round coordinate frames and prescribed finite marks. -/
theorem exists_compactly_supported_framed_cuff_change
    {ι : Type*} [Finite ι] (A B : ℂ ≃ₜ ℂ) (p q : ι → ℂ)
    (hp : Injective p) (hq : Injective q)
    (hA : ∀ i, ‖A.symm (p i)‖ ≠ 1) (hB : ∀ i, ‖B.symm (q i)‖ ≠ 1)
    (hSide : ∀ i, ‖A.symm (p i)‖ < 1 ↔ ‖B.symm (q i)‖ < 1) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ),
      IsCompact K ∧ EqOn H id Kᶜ ∧ (∀ i, H (p i) = q i) ∧
      H '' (A '' sphere (0 : ℂ) 1) = B '' sphere (0 : ℂ) 1 := by
  let D := wholeFrameDisk A
  let E := wholeFrameDisk B
  have hD := wholeFrameDisk_range A
  have hE := wholeFrameDisk_range B
  have hTraceA := disk_boundary_of_framed_image D A hD
  have hTraceB := disk_boundary_of_framed_image E B hE
  have hInA := disk_inside_of_framed_image D A hD
  have hInB := disk_inside_of_framed_image E B hE
  have hNo (F : ℂ ≃ₜ ℂ) (z : ℂ) (hz : ‖F.symm z‖ ≠ 1) : z ∉ F '' sphere (0 : ℂ) 1 := by
    rintro ⟨w,hw,rfl⟩
    apply hz
    rw [F.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hw
  obtain ⟨H,ρ,K,hK,hFix,hMarks,hMap⟩ :=
    exists_relative_jordan_change_matching_marks D E p q hp hq
      (fun i hz => hNo A (p i) (hA i) (hTraceA ▸ hz))
      (fun i hz => hNo B (q i) (hB i) (hTraceB ▸ hz))
      (fun i => (hInA (p i)).trans ((hSide i).trans (hInB (q i)).symm))
  refine ⟨H,K,hK,hFix,hMarks,?_⟩
  rw [←hTraceA,←hTraceB,←closedLoop_range_circleMap,←closedLoop_range_circleMap,←range_comp]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨ρ z,(hMap z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨ρ.symm z,?_⟩
    simpa only [Function.comp_apply,ρ.apply_symm_apply] using hMap (ρ.symm z)

#print axioms exists_compactly_supported_framed_cuff_change

end WP.Topology.PlanarMarkedJordanChange
