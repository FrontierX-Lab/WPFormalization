import Papers.WP.Proof.Geometry.CuspClassLocalFiniteness
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks

/-! The literal fixed disks on the infinite filling form a locally finite
family. A compact old window together with all the cap disks it touches
is compact on the same filled carrier. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The closed cusp disk cut at the indicated original depth, including
its old neck and its own added center. -/
def bufferedClosedCap (d : ℝ) (c : ParabolicCuspClass Γ) : Set (FilledPoint Γ) :=
  oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c}

theorem isCompact_bufferedClosedCap {d : ℝ} (hd : 0 < d) (hdfill : d < fillCut)
    (c : ParabolicCuspClass Γ) : IsCompact (bufferedClosedCap Γ d c) := by
  rw [bufferedClosedCap,← range_closedCenterDisk_at_depth Γ c d hd hdfill]
  exact isCompact_closedCenterDisk_range Γ c _ (cuspDiskRadius_strictMono hd hdfill)

private theorem bufferedClosedCap_subset_centerRange {d : ℝ} (hd : 0 < d) (hdfill : d < fillCut)
    (c : ParabolicCuspClass Γ) : bufferedClosedCap Γ d c ⊆ range (centerChart Γ c) := by
  rw [bufferedClosedCap,← range_closedCenterDisk_at_depth Γ c d hd hdfill]
  rintro _ ⟨w,rfl⟩
  exact ⟨⟨w.val,w.property.trans_lt (cuspDiskRadius_strictMono hd hdfill)⟩,rfl⟩

@[simp] theorem oldPoint_preimage_bufferedClosedCap (d : ℝ) (c : ParabolicCuspClass Γ) :
    oldPoint Γ ⁻¹' bufferedClosedCap Γ d c = closure (cuspClassRegionAt Γ d c) := by
  rw [bufferedClosedCap,preimage_union,
    preimage_image_eq _ (show Function.Injective (oldPoint Γ) from Sum.inl_injective)]
  have h : oldPoint Γ ⁻¹' {newPoint Γ c} = ∅ := by
    ext x
    change ((Sum.inl x : FilledPoint Γ) = Sum.inr c) ↔ False
    simp
  rw [h,union_empty]

/-- No neighborhood of a filled point is forced to meet infinitely many
of the actual compact buffered cap disks, even for an infinite-area source. -/
theorem locallyFinite_bufferedClosedCaps {d : ℝ} (hd : 0 < d) (hdfill : d < fillCut) :
    LocallyFinite (bufferedClosedCap Γ d) := by
  intro p
  cases p with
  | inl x =>
    have hdq : d < 1/4 := hdfill.trans_le fillCut_small
    let U := ball x (1/4-d)
    have hU : IsOpen (oldPoint Γ '' U) := (oldPoint_isOpenMap Γ) _ isOpen_ball
    refine ⟨oldPoint Γ '' U,hU.mem_nhds ⟨x,mem_ball_self (sub_pos.mpr hdq),rfl⟩,?_⟩
    apply (deep_cusp_tails_touching_old_ball_subsingleton Γ d x).finite.subset
    rintro c ⟨z,hz,⟨y,hy,rfl⟩⟩
    change y ∈ oldPoint Γ ⁻¹' bufferedClosedCap Γ d c at hz
    rw [oldPoint_preimage_bufferedClosedCap] at hz
    exact ⟨y,hz,hy⟩
  | inr c =>
    let U := range (centerChart Γ c)
    have hU : IsOpen U := (centerChart_isOpenEmbedding Γ c).isOpen_range
    refine ⟨U,hU.mem_nhds ((newPoint_mem_center_range Γ c c).mpr rfl),?_⟩
    apply (Set.finite_singleton c).subset
    rintro b ⟨z,hz,hU⟩
    apply Set.mem_singleton_iff.mpr
    by_contra hbc
    exact Set.disjoint_left.mp (centerChart_ranges_disjoint Γ b c hbc)
      (bufferedClosedCap_subset_centerRange Γ hd hdfill b hz) hU

/-- The exact compact old window and all touching disks form a compact
subset of the original filled surface. This is the compact region used
after replacing bounded-length disk excursions by old neck arcs. -/
theorem compact_old_piece_with_touching_caps {d : ℝ} (hd : 0 < d) (hdfill : d < fillCut)
    {K : Set (OrbitSurface Γ)} (hK : IsCompact K) :
    IsCompact (oldPoint Γ '' K ∪
      ⋃ c ∈ {c : ParabolicCuspClass Γ | (closure (cuspClassRegionAt Γ d c) ∩ K).Nonempty},
        bufferedClosedCap Γ d c) := by
  apply (hK.image (continuous_oldPoint Γ)).union
  exact (finite_deep_cusp_tails_meeting_compact Γ (hdfill.trans_le fillCut_small) hK).isCompact_biUnion
    (fun c _ => isCompact_bufferedClosedCap Γ hd hdfill c)

end WP.V5.Local.ConformalWitness.CuspDiskFamily
