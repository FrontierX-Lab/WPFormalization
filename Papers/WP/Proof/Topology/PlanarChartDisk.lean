import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A round disk within an actual open planar chart supplies literal
Jordan disk data with the original boundary parameterization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped Topology Pointwise

namespace WP.Topology.PlanarChartDisk

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open PlanarJordanBridge (circleParam continuous_circleParam circleParam_closes circleParam_surjOn)
open SimpleLoopPrimitive (circleDomain circleDomain_mk)

theorem image_interior_of_openEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (A : Set X) :
    f '' interior A = interior (f '' A) := by
  apply Subset.antisymm
  · exact interior_maximal (image_mono interior_subset) (hf.isOpenMap _ isOpen_interior)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    refine ⟨x,?_ ,rfl⟩
    have hOpen : IsOpen (f ⁻¹' interior (f '' A)) := isOpen_interior.preimage hf.continuous
    have hSub : f ⁻¹' interior (f '' A) ⊆ A := by
      intro z hz
      exact hf.injective.mem_set_image.mp (interior_subset hz)
    exact interior_maximal hSub hOpen hy

variable {U : Set ℂ} (hU : IsOpen U) (f : U → ℂ) (hf : IsOpenEmbedding f)
variable (r : ℝ) (hr : 0 < r) (hR : closedBall (0 : ℂ) r ⊆ U)

include hr in
theorem diskScale_mem_closedBall (z : ClosedDisk) : r • z.val ∈ closedBall (0 : ℂ) r := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le
    (by simpa only [ClosedDisk,mem_closedBall,dist_zero_right] using z.property)

private def diskScale (z : ClosedDisk) : U := ⟨r • z.val,hR (diskScale_mem_closedBall r hr z)⟩

private def sphereDisk (z : Metric.sphere (0 : ℂ) 1) : ClosedDisk :=
  ⟨z.val,sphere_subset_closedBall z.property⟩

/-- The original round parameter disk in an open planar chart. -/
def diskMap : C(ClosedDisk,ℂ) :=
  ⟨fun z => f (diskScale r hr hR z),
    hf.continuous.comp ((continuous_subtype_val.const_smul r).subtype_mk _)⟩

theorem diskMap_apply (z : ClosedDisk) :
    diskMap f hf r hr hR z = f ⟨r • z.val,(diskScale r hr hR z).property⟩ := rfl

private theorem diskScale_image (A : Set ClosedDisk) :
    diskScale r hr hR '' A = Subtype.val ⁻¹' ((fun x : ℂ => r • x) '' (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.val,⟨z,hz,rfl⟩,rfl⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hx⟩
    exact ⟨z,hz,Subtype.ext hx⟩

private theorem diskScale_range :
    range (diskScale r hr hR) = Subtype.val ⁻¹' closedBall (0 : ℂ) r := by
  rw [← image_univ,diskScale_image]
  have h := (smul_unitClosedBall_of_nonneg (E := ℂ) hr.le)
  change r • closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) r at h
  have he : (Subtype.val : ClosedDisk → ℂ) '' univ = closedBall (0 : ℂ) 1 := by
    ext z
    exact ⟨fun ⟨w,_,hw⟩ => hw ▸ w.property,fun hz => ⟨⟨z,hz⟩,mem_univ _,rfl⟩⟩
  rw [he,← h]
  rfl

private theorem diskScale_open_inner :
    IsOpen (diskScale r hr hR '' {z : ClosedDisk | dist z.val 0 < 1}) := by
  rw [diskScale_image]
  have he : Subtype.val '' {z : ClosedDisk | dist z.val 0 < 1} = ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z,ball_subset_closedBall hz⟩,hz,rfl⟩
  rw [he]
  have h : (fun x : ℂ => r • x) '' ball (0 : ℂ) 1 = ball (0 : ℂ) r :=
    smul_unitBall_of_pos hr
  rw [h]
  exact isOpen_ball.preimage continuous_subtype_val

private theorem continuous_sphereDisk : Continuous sphereDisk :=
  continuous_subtype_val.subtype_mk _

private def chartLoop : ClosedLoop ℂ where
  map := ⟨fun t => diskMap f hf r hr hR (sphereDisk (circleParam t.val)),
    (diskMap f hf r hr hR).continuous.comp (continuous_sphereDisk.comp
      (continuous_circleParam.comp continuous_subtype_val))⟩
  closed := congrArg ((diskMap f hf r hr hR) ∘ sphereDisk) circleParam_closes

/-- Exact Jordan disk data from the same open chart on the full
parameter disk and on its original Euclidean boundary. -/
def chartDisk : DiskBoundedBy (chartLoop f hf r hr hR) where
  map := diskMap f hf r hr hR
  embedding := by
    let _ : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp
      (isCompact_closedBall (0 : ℂ) 1)
    have hInj : Injective (diskMap f hf r hr hR) := by
      intro a b h
      have h' := congrArg Subtype.val (hf.injective h)
      apply Subtype.ext
      exact (LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').injective h'
    exact ((diskMap f hf r hr hR).continuous.isClosedEmbedding hInj).isEmbedding
  circle := circleDomain
  boundary := fun z => by
    induction z using Quot.ind with
    | _ t => rw [circleDomain_mk]; rfl
  inner_open := by
    change IsOpen ((f ∘ diskScale r hr hR) '' _)
    simpa only [image_image,Function.comp_def] using hf.isOpenMap _ (diskScale_open_inner r hr hR)
  frontier_eq := by
    let _ : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp
      (isCompact_closedBall (0 : ℂ) 1)
    let B : Set U := Subtype.val ⁻¹' closedBall (0 : ℂ) r
    have hB : range (diskMap f hf r hr hR) = f '' B := by
      change range (f ∘ diskScale r hr hR) = _
      rw [range_comp,diskScale_range]
    have hClosed : IsClosed (range (diskMap f hf r hr hR)) :=
      (isCompact_range (diskMap f hf r hr hR).continuous).isClosed
    have hIn : interior B = Subtype.val ⁻¹' ball (0 : ℂ) r := by
      have hval : IsOpenEmbedding (Subtype.val : U → ℂ) :=
        hU.isOpenEmbedding_subtypeVal
      have hI := image_interior_of_openEmbedding hval B
      have hu : (Subtype.val : U → ℂ) '' B = closedBall (0 : ℂ) r := by
        ext z
        exact ⟨fun ⟨x,hx,hxz⟩ => hxz ▸ hx,fun hz => ⟨⟨z,hR hz⟩,hz,rfl⟩⟩
      rw [hu,interior_closedBall _ hr.ne'] at hI
      ext z
      rw [← hI]
      exact hval.injective.mem_set_image.symm
    have hF : (chartLoop f hf r hr hR).trace = f '' (Subtype.val ⁻¹' sphere (0 : ℂ) r) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        refine ⟨diskScale r hr hR (sphereDisk (circleParam t.val)),?_,rfl⟩
        change dist (r • (circleParam t.val).val) 0 = r
        rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp (circleParam t.val).property,mul_one]
      · rintro ⟨y,hy,rfl⟩
        have hs : ‖y.val‖ = r := mem_sphere_zero_iff_norm.mp hy
        let w : Metric.sphere (0 : ℂ) 1 := ⟨r⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hs,inv_mul_cancel₀ hr.ne'])⟩
        obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ w)
        refine ⟨⟨t,ht⟩,congrArg f (Subtype.ext ?_)⟩
        change r • (circleParam t).val = y.val
        rw [he,show w.val = r⁻¹ • y.val from rfl,smul_inv_smul₀ hr.ne']
    rw [frontier,hClosed.closure_eq,hB,← image_interior_of_openEmbedding hf,hIn,hF]
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      refine ⟨x,?_ ,rfl⟩
      have hx' : dist x.val 0 ≤ r := hx
      have hn' : ¬ dist x.val 0 < r := fun he => hn ⟨x,he,rfl⟩
      exact le_antisymm hx' (not_lt.mp hn')
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,le_of_eq hx,rfl⟩,?_⟩
      rintro ⟨w,hw,hwe⟩
      have hlt : dist x.val 0 < r := (hf.injective hwe) ▸ hw
      exact hlt.ne hx

theorem chartDisk_identity_range (s : ℝ) (hs : 0 < s) :
    range (chartDisk isOpen_univ (fun x : (univ : Set ℂ) => x.val)
      isOpen_univ.isOpenEmbedding_subtypeVal s hs (subset_univ _)).map = closedBall (0 : ℂ) s := by
  change range (Subtype.val ∘ diskScale s hs (subset_univ _)) = _
  rw [range_comp,diskScale_range]
  ext z
  exact ⟨fun ⟨x,hx,hxz⟩ => hxz ▸ hx,fun hz => ⟨⟨z,mem_univ _⟩,hz,rfl⟩⟩

end WP.Topology.PlanarChartDisk
