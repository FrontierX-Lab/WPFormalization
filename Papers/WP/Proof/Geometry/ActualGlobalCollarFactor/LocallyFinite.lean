import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.Factor
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.LocalFiniteness

/-! The identical collar inflation on a quotient of any area. Local finiteness
of the actual buffers makes the defining series a genuine local finite sum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped Manifold ContDiff Topology BigOperators UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.GlobalCollarFactor
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.RelativeCollar
open WP.V5.Local.WPSource WP.V5.Local.Representation WP.V5.Spectral.ModifiedArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- All original short primitive classes appear, including on an
infinite-area quotient, with the original smooth relative factor. -/
def groupGlobalFactor (x : OrbitSurface Γ) : ℝ :=
  1 + ∑' c : {c : Classes.Primitive Γ // Classes.length Γ c ≤ collarDelta},
    (groupRelativeFactor Γ c.val x - 1)

theorem groupGlobalFactor_ge_one (x : OrbitSurface Γ) : 1 ≤ groupGlobalFactor Γ x :=
  le_add_of_nonneg_right (tsum_nonneg fun c => sub_nonneg.mpr (groupRelativeFactor_ge_one Γ c.val x))

theorem groupGlobalFactor_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (groupGlobalFactor Γ) := by
  classical
  intro x
  obtain ⟨V,hV,hFin⟩ := locallyFinite_actual_short_buffers Γ x
  have hLocal : groupGlobalFactor Γ =ᶠ[𝓝 x]
      (fun z => 1 + ∑ c ∈ hFin.toFinset, (groupRelativeFactor Γ c.val z - 1)) := by
    filter_upwards [hV] with z hz
    unfold groupGlobalFactor
    congr 1
    apply tsum_eq_sum
    intro c hc
    have hout : z ∉ classBufferedRegion Γ c.val :=
      fun h => hc (hFin.mem_toFinset.mpr ⟨z,h,hz⟩)
    rw [groupRelativeFactor_eq_one_outside Γ c.val z hout,sub_self]
  have hFiniteSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun z => 1 + ∑ c ∈ hFin.toFinset, (groupRelativeFactor Γ c.val z - 1)) := by
    apply contMDiff_const.add
    apply ContMDiff.sum
    intro c _
    exact (groupRelativeFactor_smooth Γ c.val c.property).sub contMDiff_const
  exact (hFiniteSmooth x).congr_of_eventuallyEq hLocal

/-- A point in a short class buffer has only that original collar factor.
The short collars are disjoint without any finite area premise. -/
theorem groupGlobalFactor_eq_single (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c ≤ collarDelta) (q : OrbitSurface Γ)
    (hq : q ∈ classBufferedRegion Γ c) :
    groupGlobalFactor Γ q = groupRelativeFactor Γ c q := by
  classical
  let a : {d : Classes.Primitive Γ // Classes.length Γ d ≤ collarDelta} := ⟨c,hc⟩
  have hsum : (∑' d : {d : Classes.Primitive Γ // Classes.length Γ d ≤ collarDelta},
      (groupRelativeFactor Γ d.val q - 1)) = groupRelativeFactor Γ c q - 1 := by
    apply tsum_eq_single a
    intro d hd
    have hdc : c ≠ d.val := fun h => hd (Subtype.ext h.symm)
    have hShort : collarDelta < 2 * WP.External.HyperbolicPacking.epsilon := by
      simpa only [WP.External.HyperbolicPacking.epsilon,show (2:ℝ)*(1/4)=1/2 by norm_num]
        using collarDelta_lt_half
    have hDisj := classCollars_disjoint_of_short Γ c d.val
      (hc.trans_lt hShort) (d.property.trans_lt hShort) hdc
    have hout : q ∉ classBufferedRegion Γ d.val :=
      fun h => disjoint_left.mp hDisj (class_buffer_subset_standard_collar Γ c hc hq)
        (class_buffer_subset_standard_collar Γ d.val d.property h)
    rw [groupRelativeFactor_eq_one_outside Γ d.val q hout,sub_self]
  rw [groupGlobalFactor,hsum]
  ring

/-- Away from all original short buffers the old collar tensor is unchanged. -/
theorem groupGlobalFactor_eq_one_outside (q : OrbitSurface Γ)
    (hq : ∀ c : Classes.Primitive Γ, Classes.length Γ c ≤ collarDelta →
      q ∉ classBufferedRegion Γ c) : groupGlobalFactor Γ q = 1 := by
  have hZero (c : {c : Classes.Primitive Γ // Classes.length Γ c ≤ collarDelta}) :
      groupRelativeFactor Γ c.val q - 1 = 0 := by
    rw [groupRelativeFactor_eq_one_outside Γ c.val q (hq c.val c.property),sub_self]
  simp only [groupGlobalFactor,hZero,tsum_zero,add_zero]

/-- The original activation never meets any actual parabolic cusp tail.
This holds without a finite cusp atlas or a finite short-class catalogue. -/
theorem groupGlobalFactor_eq_one_on_cuspClass (e : ℝ) (he : e ≤ 1/4)
    (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ) (hq : q ∈ cuspClassRegionAt Γ e c) :
    groupGlobalFactor Γ q = 1 := by
  rw [cuspClassRegionAt_representative] at hq
  let b := cuspClassPrimitive Γ c
  have hZero (j : {j : Classes.Primitive Γ // Classes.length Γ j ≤ collarDelta}) :
      groupRelativeFactor Γ j.val q - 1 = 0 := by
    have hd := actual_short_buffer_cusp_disjoint Γ j.val j.property b.val
      b.property.2.1 b.property.1 e he
    rw [groupRelativeFactor_eq_one_outside Γ j.val q (fun h => Set.disjoint_left.mp hd h hq),sub_self]
  simp only [groupGlobalFactor,hZero,tsum_zero,add_zero]

/-- Restricting the locally finite formula to an original finite
labelled source gives the existing exact finite inflation. -/
theorem groupGlobalFactor_eq_globalFactor {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) (q : OrbitSurface C.lift.group) :
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    groupGlobalFactor C.lift.group q = globalFactor C q := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let s := sourceShortClasses C
  let e : {c // c ∈ s} ≃ {c : Classes.Primitive C.lift.group // Classes.length C.lift.group c ≤ collarDelta} :=
    Equiv.subtypeEquivRight (mem_allShortClasses C.lift.group (source_actual_area_finite C))
  unfold groupGlobalFactor globalFactor
  congr 1
  rw [← e.tsum_eq (fun c => groupRelativeFactor C.lift.group c.val q - 1),tsum_fintype,
    Finset.univ_eq_attach]
  change ∑ c ∈ s.attach, (relativeFactor C c.val q - 1) = ∑ c ∈ s, (relativeFactor C c q - 1)
  exact Finset.sum_attach s (fun c => relativeFactor C c q - 1)

end WP.V5.Spectral.GlobalCollarFactor
