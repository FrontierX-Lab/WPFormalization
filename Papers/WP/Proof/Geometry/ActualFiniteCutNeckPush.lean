import Papers.WP.Proof.Topology.ActualRestrictedCuspPush

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.CuspPush

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCusps.PushIn PhysicalCuspLabels
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "Ke" => finiteCutCompactCore Δ F z hz

def closedCuspSet : Set (OrbitSurface Γ) :=
  ⋃ c : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ e c)

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

include hf in
theorem exists_ambient_push :
    ∃ H : OrbitSurface Γ ≃ₜ ↥((closedCuspSet Δ F z hz)ᶜ),
      (∀ x, (∀ c, x ∉ cuspClassRegionAt Γ (outerDepth Δ F z hz) c) → (H x).val = x) ∧
      (∀ c, ∀ x ∈ closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c),
        (H x).val = (singleAmbient Δ F z hz c x).val) ∧
      (∀ x, (H x).val ∈ imageDomain Γ C ↔ x ∈ imageDomain Γ C) ∧
      (∀ y, H.symm y ∈ imageDomain Γ C ↔ y.val ∈ imageDomain Γ C) := by
  classical
  let U := fun c : ParabolicCuspClass Γ => cuspClassRegionAt Γ (outerDepth Δ F z hz) c
  let T := fun c : ParabolicCuspClass Γ => closure (cuspClassRegionAt Γ e c)
  have hTU (c) : T c ⊆ U c := by
    change closure (cuspClassRegionAt Γ e c) ⊆
      cuspClassRegionAt Γ (outerDepth Δ F z hz) c
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    exact innerClosedTail_subset_outer Γ (cuspClassPrimitive Γ c).val
      (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
      (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e (outerDepth Δ F z hz)
      (outerDepth_bounds Δ F z hz).1 (outerDepth_bounds Δ F z hz).2.1
      (outerDepth_bounds Δ F z hz).2.2.2
  obtain ⟨H0, hfixed, hlocal⟩ := exists_finiteDisjointPush U T (singleAmbient Δ F z hz)
    hTU (cuspClassClosedTails_pairwiseDisjoint Γ (outerDepth Δ F z hz)
      ((outerDepth_bounds Δ F z hz).1.trans (outerDepth_bounds Δ F z hz).2.1)
      (outerDepth_bounds Δ F z hz).2.2.2)
    (singleAmbient_fixed Δ F z hz)
    (fun c x hx => (singleAmbient_mem_closure_iff Δ F z hz c x).mpr hx)
    (finiteCutCuspEnumeration Δ F z hz hf).toFinset
  have heq : finiteAvoidingSet T (finiteCutCuspEnumeration Δ F z hz hf).toFinset =
      (closedCuspSet Δ F z hz)ᶜ := by
    ext x
    simp [finiteAvoidingSet, T, closedCuspSet]
  let H := H0.trans (Homeomorph.setCongr heq)
  have hfix (x) (hx : ∀ c, x ∉ U c) : (H x).val = x := hfixed x (fun c _ => hx c)
  have houtside (x) (hx : x ∉ imageDomain Γ C) : (H x).val = x := by
    apply hfix
    intro c hc
    exact hx (Set.image_mono subset_closure (outer_support Δ F z hz c (subset_closure hc)))
  have hA (x) : (H x).val ∈ imageDomain Γ C ↔ x ∈ imageDomain Γ C :=
    WP.Topology.RestrictedAvoiding.preserves_set_of_fixed_complement
      (imageDomain Γ C) _ H houtside x
  refine ⟨H, hfix, ?_, hA, ?_⟩
  · intro c x hx
    exact hlocal c (by simpa only [List.mem_toFinset] using
      mem_finiteCutCuspEnumeration Δ F z hz hf c) x hx
  · intro y
    have h := hA (H.symm y)
    rw [H.apply_symm_apply] at h
    exact h.symm

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

def neckSet : Set Ke := ⋃ c : ParabolicCuspClass Γ, range (coreNeck Δ F hs hd z hz hf c)

/-- The converse is proved from the whole original signed horocycle parameter range. -/
theorem neckSet_mem_iff (p : Ke) : p ∈ neckSet Δ F z hz hf hs hd ↔
    ∃ c : ParabolicCuspClass Γ, p.val.val ∈ frontier (cuspClassRegionAt Γ e c) := by
  constructor
  · intro hp
    obtain ⟨c, u, rfl⟩ := mem_iUnion.mp hp
    exact ⟨c, coreNeck_frontier Δ F hs hd z hz hf c u⟩
  · rintro ⟨c, hc⟩
    rw [cuspClassRegionAt_representative,
      frontier_cuspRegion Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
        (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
        (cuspClassShift_ne_zero Γ c) e (finiteCutCoreDepth_pos Δ F z hz)
        (finiteCutCoreDepth_lt_quarter Δ F z hz)] at hc
    obtain ⟨u, hu⟩ := hc
    refine mem_iUnion.mpr ⟨c, u, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hu

theorem avoiding_mem_core (p : Space Γ C) (hp : p.val ∉ closedCuspSet Δ F z hz) : p ∈ Ke := by
  by_contra hn
  have hpc : p ∈ Keᶜ := hn
  rw [finiteCutCompactCore_cusp_complement] at hpc
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpc
  exact hp (mem_iUnion.mpr ⟨c, subset_closure hc⟩)

theorem avoiding_iff_not_neck (p : Ke) :
    p.val.val ∉ closedCuspSet Δ F z hz ↔ p ∉ neckSet Δ F z hz hf hs hd := by
  constructor
  · intro hp hn
    obtain ⟨c, hc⟩ := (neckSet_mem_iff Δ F z hz hf hs hd p).mp hn
    exact hp (mem_iUnion.mpr ⟨c, frontier_subset_closure hc⟩)
  · intro hp hn
    obtain ⟨c, hc⟩ := mem_iUnion.mp hn
    have hnot : p.val.val ∉ cuspClassRegionAt Γ e c := by
      intro hu
      have hpc : p.val ∈ Keᶜ := by
        rw [finiteCutCompactCore_cusp_complement]
        exact mem_iUnion.mpr ⟨c, hu⟩
      exact hpc p.property
    apply hp
    apply (neckSet_mem_iff Δ F z hz hf hs hd p).mpr
    refine ⟨c, hc, ?_⟩
    rw [(isOpen_cuspClassRegionAt Γ e c).interior_eq]
    exact hnot

def avoidingNeckHomeomorph :
    {p : Space Γ C // p.val ∉ closedCuspSet Δ F z hz} ≃ₜ
      ↥((neckSet Δ F z hz hf hs hd)ᶜ) where
  toFun p := ⟨⟨p.val, avoiding_mem_core Δ F z hz p.val p.property⟩,
    (avoiding_iff_not_neck Δ F z hz hf hs hd _).mp p.property⟩
  invFun y := ⟨y.val.val, (avoiding_iff_not_neck Δ F z hz hf hs hd y.val).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A true homeomorphism of the SAME Q, with physical points fixed and exact signed heights. -/
theorem exists_original_neck_push :
    ∃ H : OrbitSurface Γ ≃ₜ ↥((closedCuspSet Δ F z hz)ᶜ),
      (∀ x, (H x).val ∈ imageDomain Γ C ↔ x ∈ imageDomain Γ C) ∧
      (∀ y, H.symm y ∈ imageDomain Γ C ↔ y.val ∈ imageDomain Γ C) ∧
      ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
        (∀ p, (P p).val.val.val = (H p.val).val) ∧
        (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
        ∀ c, ∀ r : AddCircle (cuspClassShift Γ c) ×
            Ici (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz)),
          (P (outerTailPoint Δ F z hz c r)).val.val.val =
            actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
              (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
              (r.1, heightCompress
                (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz))
                (cuspCutHeight (cuspClassShift Γ c) e) r.2.val) := by
  obtain ⟨H, hfixed, hlocal, hA, hAi⟩ := exists_ambient_push Δ F z hz hf
  let P := (WP.Topology.RestrictedAvoiding.restrictAvoiding (imageDomain Γ C)
    (closedCuspSet Δ F z hz) H hA).trans (avoidingNeckHomeomorph Δ F z hz hf hs hd)
  refine ⟨H, hA, hAi, P, fun _ => rfl, ?_, ?_⟩
  · intro p hp
    apply Subtype.ext
    change (H p.val).val = p.val
    apply hfixed
    intro c hc
    have hinside := outer_support Δ F z hz c (subset_closure hc)
    have hsub : componentOrbitImage Δ F z ⊆ interior (imageDomain Γ C) :=
      interior_maximal (image_mono subset_closure)
        ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (cutComponent_open Δ F z))
    exact disjoint_left.mp disjoint_interior_frontier (hsub hinside) hp
  · intro c r
    change (H (outerTailPoint Δ F z hz c r).val).val = _
    rw [hlocal c _ (outerTailPoint_mem Δ F z hz c r)]
    exact singleAmbient_height Δ F z hz c r

end WP.Geometry.HyperbolicModel.FiniteCut.CuspPush
