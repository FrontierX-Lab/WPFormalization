import Papers.WP.Proof.Topology.CuspHeightRayStrip
import Papers.WP.Proof.Geometry.SingleCuspDeformation
import Papers.WP.Proof.Geometry.ActualCoreInwardCuspCollars

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps.PushIn

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ η : ℝ) (hδ : 0 < δ) (hδη : δ < η) (hη : η < 1 / 4)

local notation "A" => cuspCutHeight q η
local notation "B" => cuspCutHeight q δ
local notation "U" => cuspRegion Γ η γ
local notation "T" => closure (cuspRegion Γ δ γ)
local notation "Eη" => actualClosedTailHomeomorph Γ γ hγ P q hform hq η (hδ.trans hδη) hη
local notation "Eδ" => actualClosedTailHomeomorph Γ γ hγ P q hform hq δ hδ (hδη.trans hη)

include hγ hform hq hδ hδη hη

theorem innerClosedTail_subset_outer : T ⊆ U := by
  intro x hx
  obtain ⟨r, hr⟩ := (Eδ).surjective ⟨x, hx⟩
  have hAB : A < B := cuspCutHeight_strictAnti q hq hδ hδη
  let s : AddCircle q × Ici A := (r.1, ⟨r.2.val, hAB.le.trans r.2.property⟩)
  have he : (Eη s).val = x := congrArg Subtype.val hr
  rw [← he]
  exact (actualClosedTailHomeomorph_mem Γ γ hγ P q hform hq η
    (hδ.trans hδη) hη s).mpr (hAB.trans_le r.2.property)

theorem outerTail_inner_mem_iff (r : AddCircle q × Ici A) :
    (Eη r).val ∈ T ↔ B ≤ r.2.val := by
  have hAB : A < B := cuspCutHeight_strictAnti q hq hδ hδη
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := (Eδ).surjective ⟨(Eη r).val, hx⟩
    let t : AddCircle q × Ici A := (s.1, ⟨s.2.val, hAB.le.trans s.2.property⟩)
    have hval : (Eδ s).val = (Eη r).val := congrArg (fun v : T => v.val) hs
    have he : Eη t = Eη r := by
      apply Subtype.ext
      simpa only [actualClosedTailHomeomorph_coe, t] using hval
    have hh := congrArg (fun v : AddCircle q × Ici A => v.2.val) ((Eη).injective he)
    exact hh ▸ s.2.property
  · intro hy
    let s : AddCircle q × Ici B := (r.1, ⟨r.2.val, hy⟩)
    have he : (Eδ s).val = (Eη r).val := rfl
    rw [← he]
    exact (Eδ s).property

/-- The actual finite-height band is exactly the original outer closed tail minus
its original deeper closed tail, with no change to its signed circular coordinate. -/
def actualTailBandHomeomorph :
    AddCircle q × Ico A B ≃ₜ {x : OrbitSurface Γ // x ∈ closure U ∧ x ∉ T} where
  toFun r :=
    let s : AddCircle q × Ici A := (r.1, ⟨r.2.val, r.2.property.1⟩)
    ⟨(Eη s).val, (Eη s).property,
      fun h => (not_le_of_gt r.2.property.2)
        ((outerTail_inner_mem_iff Γ γ hγ P q hform hq δ η hδ hδη hη s).mp h)⟩
  invFun x := by
    let r := (Eη).symm ⟨x.val, x.property.1⟩
    have hn : ¬B ≤ r.2.val := by
      intro hh
      have hm := (outerTail_inner_mem_iff Γ γ hγ P q hform hq δ η hδ hδη hη r).mpr hh
      exact x.property.2 (by simpa only [r, Homeomorph.apply_symm_apply] using hm)
    exact (r.1, ⟨r.2.val, r.2.property, lt_of_not_ge hn⟩)
  left_inv r := by
    apply Prod.ext
    · change ((Eη).symm (Eη (r.1, ⟨r.2.val, r.2.property.1⟩))).1 = r.1
      rw [(Eη).symm_apply_apply]
    · apply Subtype.ext
      change ((Eη).symm (Eη (r.1, ⟨r.2.val, r.2.property.1⟩))).2.val = r.2.val
      rw [(Eη).symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun v : closure U => v.val) ((Eη).apply_symm_apply ⟨x.val, x.property.1⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((Eη).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  continuous_invFun := by
    have hR : Continuous (fun x : {x : OrbitSurface Γ // x ∈ closure U ∧ x ∉ T} =>
        (Eη).symm ⟨x.val, x.property.1⟩) :=
      (Eη).symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact hR.fst.prodMk ((continuous_subtype_val.comp hR.snd).subtype_mk _)

/-- This local closed-tail homeomorphism is internally constructed from the original
cusp coordinates and the proved two-sided height map. -/
def actualClosedTailPushIn :
    closure U ≃ₜ {x : OrbitSurface Γ // x ∈ closure U ∧ x ∉ T} :=
  (Eη).symm.trans ((Homeomorph.prodCongr (Homeomorph.refl (AddCircle q))
    (heightRayStripHomeomorph A B (cuspCutHeight_strictAnti q hq hδ hδη))).trans
      (actualTailBandHomeomorph Γ γ hγ P q hform hq δ η hδ hδη hη))

theorem actualClosedTailPushIn_fixed (x : closure U) (hx : x.val ∉ U) :
    (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη x).val = x.val := by
  let r := (Eη).symm x
  have hnot : ¬A < r.2.val := by
    intro hh
    have hm := (actualClosedTailHomeomorph_mem Γ γ hγ P q hform hq η
      (hδ.trans hδη) hη r).mpr hh
    exact hx (by simpa only [r, Homeomorph.apply_symm_apply] using hm)
  have hh : r.2.val = A := le_antisymm (le_of_not_gt hnot) r.2.property
  have he : (r.1, (⟨heightCompress A B r.2.val,
      (heightCompress_mem (cuspCutHeight_strictAnti q hq hδ hδη) r.2.property).1⟩ : Ici A)) =
        r := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change heightCompress A B r.2.val = r.2.val
      simp only [hh, heightCompress_base]
  change (Eη (r.1, ⟨heightCompress A B r.2.val, _⟩)).val = x.val
  rw [he]
  exact congrArg Subtype.val ((Eη).apply_symm_apply x)

/-- The entire actual ambient surface is homeomorphic to the complement of the
original deeper closed cusp tail. This is a true inverse construction, not a retraction. -/
def singleCuspPushInHomeomorph : OrbitSurface Γ ≃ₜ ↥(Tᶜ) :=
  closedTailPushInHomeomorph U T
    (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη)
    (isOpen_cuspRegion Γ η γ) (innerClosedTail_subset_outer Γ γ hγ P q hform hq δ η hδ hδη hη)
    (actualClosedTailPushIn_fixed Γ γ hγ P q hform hq δ η hδ hδη hη)

theorem singleCuspPushInHomeomorph_fixed (x : OrbitSurface Γ) (hx : x ∉ U) :
    (singleCuspPushInHomeomorph Γ γ hγ P q hform hq δ η hδ hδη hη x).val = x :=
  tailForward_fixed U T (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη)
    (actualClosedTailPushIn_fixed Γ γ hγ P q hform hq δ η hδ hδη hη) x hx

theorem singleCuspPushInHomeomorph_mem_closure_iff (x : OrbitSurface Γ) :
    (singleCuspPushInHomeomorph Γ γ hγ P q hform hq δ η hδ hδη hη x).val ∈ closure U ↔
      x ∈ closure U :=
  tailForward_mem_closure_iff U T
    (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη) x

theorem singleCuspPushInHomeomorph_apply_tail (r : AddCircle q × Ici A) :
    (singleCuspPushInHomeomorph Γ γ hγ P q hform hq δ η hδ hδη hη (Eη r).val).val =
      actualCylinderInclusion Γ γ P q hform (r.1, heightCompress A B r.2.val) := by
  change tailForward U T (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη)
    (Eη r).val = _
  rw [tailForward, dite_eq_left (Eη r).property]
  change (actualClosedTailPushIn Γ γ hγ P q hform hq δ η hδ hδη hη (Eη r)).val = _
  simp only [actualClosedTailPushIn, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

end WP.Geometry.HyperbolicCusps.PushIn
