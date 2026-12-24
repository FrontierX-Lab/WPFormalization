import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.CoreMarking.Boundary

/-! Simplicity and native interior membership of an original marked axis
are preserved by its actual unoriented primitive representative. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.CoreMarking WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)

universe u v

private theorem close_parameters_eq_of_simple {Γ : SurfaceGroup} (a : PSLAxis Γ)
    (h : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period)) {x y : ℝ}
    (hDist : dist x y < a.period) (hProj : projection Γ (a.axis x) = projection Γ (a.axis y)) :
    x = y := by
  have hPeriodic : Periodic (projection Γ ∘ a.axis) a.period := by
    intro t
    change projection Γ (a.axis (t+a.period)) = projection Γ (a.axis t)
    rw [←a.translates]
    exact projection_smul Γ a.deck _
  let s := toIcoMod a.period_pos 0 x
  let t := toIcoMod a.period_pos 0 y
  have hEq : s = t := h (toIcoMod_mem_Ico' a.period_pos x) (toIcoMod_mem_Ico' a.period_pos y)
    ((hPeriodic.sub_zsmul_eq (toIcoDiv a.period_pos 0 x)).trans
      (hProj.trans (hPeriodic.sub_zsmul_eq (toIcoDiv a.period_pos 0 y)).symm))
  obtain ⟨n,hn⟩ := (toIcoMod_eq_toIcoMod a.period_pos).mp hEq
  rw [Real.dist_eq, abs_sub_comm,hn,zsmul_eq_mul,abs_mul,abs_of_pos a.period_pos] at hDist
  have hnlt : |(n : ℝ)| < 1 := (mul_lt_iff_lt_one_left a.period_pos).mp (by
    simpa only [mul_comm] using hDist)
  have hnZ : |n| < (1 : ℤ) := by exact_mod_cast hnlt
  have hn0 : n = 0 := by
    obtain ⟨hLo,hHi⟩ := abs_lt.mp hnZ
    omega
  rw [hn0,zero_zsmul,sub_eq_zero] at hn
  exact hn.symm

/-- If two actual marked primitive words differ by conjugacy or reversal,
simplicity on the full physical period transports between them. -/
theorem marked_axis_simple_of_same_class {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (hClass : pslConjugateOrInverse a.deck b.deck) (hPeriod : a.period = b.period)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period)) :
    InjOn (projection Γ ∘ b.axis) (Ico 0 b.period) := by
  obtain ⟨g,hg⟩ := hClass
  have hAxisSet : axisSet (b.deck : PSL2) =
      (fun z : ℍ => (g : PSL2) • z) '' axisSet (a.deck : PSL2) := by
    rcases hg with he | he
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate]
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
        axisSet_conjugate,axisSet_inv]
  have hRanges : range b.axis = (fun z : ℍ => (g : PSL2) • z) '' range a.axis := by
    simpa only [axisSet_eq_range _ _ a.isometry a.period a.period_pos a.translates,
      axisSet_eq_range _ _ b.isometry b.period b.period_pos b.translates] using hAxisSet
  intro s hs t ht hProj
  change projection Γ (b.axis s) = projection Γ (b.axis t) at hProj
  have hs' : b.axis s ∈ (fun z : ℍ => (g : PSL2) • z) '' range a.axis := hRanges ▸ mem_range_self s
  have ht' : b.axis t ∈ (fun z : ℍ => (g : PSL2) • z) '' range a.axis := hRanges ▸ mem_range_self t
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hs'
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := ht'
  change (g : PSL2) • a.axis x = b.axis s at hx
  change (g : PSL2) • a.axis y = b.axis t at hy
  have hEq : projection Γ (a.axis x) = projection Γ (a.axis y) :=
    (projection_smul Γ g (a.axis x)).symm.trans
      ((congrArg (projection Γ) hx).trans
        (hProj.trans ((congrArg (projection Γ) hy).symm.trans (projection_smul Γ g (a.axis y)))))
  have hDist : dist x y < a.period := by
    have hd : dist ((g : PSL2) • a.axis x) ((g : PSL2) • a.axis y) = dist s t := by
      rw [hx,hy,b.isometry.dist_eq]
    rw [(isometry_smul ℍ (g : PSL2)).dist_eq,a.isometry.dist_eq] at hd
    rw [hd,Real.dist_eq,hPeriod]
    exact abs_lt.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  have he := close_parameters_eq_of_simple a ha hDist hEq
  exact b.isometry.injective (hx.symm.trans (he ▸ hy))

/-- The actual native class of a simple marked axis is simple. If the
physical axis lies in the open convex core, its native trace is interior. -/
theorem native_class_simple_interior_of_marked_axis {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization B.surface Γ) (a : PSLAxis Γ)
    (hS : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hI : range a.axis ⊆ interior (coreDomain Γ.val.group)) :
    let γ := B.curves.classOf (C.markedAxisEquiv a)
    SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B := by
  dsimp only
  let γ := B.curves.classOf (C.markedAxisEquiv a)
  let b := C.markedAxisEquiv.symm (B.curves.representative γ)
  have hSame : B.curves.classOf (C.markedAxisEquiv b) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hRel : pslConjugateOrInverse a.deck b.deck :=
    (C.marked_axis_class_eq_iff B.curves a b).mp hSame.symm
  have hA := (C.marked_axis_class_length_trace B.curves a).1
  have hB := (C.marked_axis_class_length_trace B.curves b).1
  rw [hSame] at hB
  have hPeriod : a.period = b.period := hA.symm.trans hB
  refine ⟨?_,?_⟩
  · apply (CoreCoordinateRealization.native_simple_iff_marked B C γ).mpr
    change InjOn (markedAxisCorePoint b) (Ico 0 (B.curves.length γ))
    rw [hB]
    intro s hs t ht h
    exact marked_axis_simple_of_same_class a b hRel hPeriod hS hs ht (congrArg Subtype.val h)
  · rw [(C.marked_axis_class_length_trace B.curves a).2,← C.image_marked_core_interior]
    apply image_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨a.axis t,hI (mem_range_self t),rfl⟩

/-- With all actual boundary components accounted for by the one cuff,
avoiding that cuff puts the complete physical axis in the open convex core. -/
theorem marked_axis_inside_core_of_single_cuff {Γ : SurfaceGroup} {m : ℕ}
    (D : BoundarySystem Γ m) (p : Deck Γ) (a : PSLAxis Γ)
    (hWalls : ∀ i, pslConjugateOrInverse p (D.axis i).deck)
    (hAvoid : axisSet (p : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => a)) :
    range a.axis ⊆ interior (coreDomain Γ.val.group) := by
  let K := coreDomain Γ.val.group
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hIn : range a.axis ⊆ K := by
    rw [←axisSet_eq_range _ _ a.isometry a.period a.period_pos a.translates]
    exact axisSet_subset_core Γ.val.group (a.deck : PSL2) a.deck.property hAx
  intro z hz
  by_contra hn
  have hzBd : z ∈ frontier K := by
    rw [frontier,(coreDomain_closed Γ.val.group).closure_eq]
    exact ⟨hIn hz,hn⟩
  let w : CoreBoundary Γ := ⟨projection Γ z,z,hzBd,rfl⟩
  obtain ⟨i,hi⟩ := D.trace_cover w
  obtain ⟨g,hg⟩ := hWalls i
  have hAxSet : axisSet ((D.axis i).deck : PSL2) =
      (fun z : ℍ => (g : PSL2) • z) '' axisSet (p : PSL2) := by
    rcases hg with he | he
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate]
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
        axisSet_conjugate,axisSet_inv]
  change projection Γ z ∈ projection Γ '' range (D.axis i).axis at hi
  rw [←axisSet_eq_range _ _ (D.axis i).isometry _ (D.axis i).period_pos
    (D.axis i).translates,hAxSet,image_image] at hi
  obtain ⟨q,hq,hProj⟩ := hi
  have hProjEq : projection Γ q = projection Γ z :=
    (projection_smul Γ g q).symm.trans hProj
  have haCut : projection Γ z ∈ downstairsCut Γ (fun _ : Fin 1 => a) :=
    mem_iUnion.mpr ⟨0,z,hz,rfl⟩
  apply hAvoid hq
  change projection Γ q ∈ downstairsCut Γ (fun _ : Fin 1 => a)
  rwa [hProjEq]

end WP.V5.Local.BorderedSource
