import Papers.WP.Proof.Geometry.ActualFiniteCutMatchingPair
import Papers.WP.Proof.Topology.ActualMarkedCoreCircleLabels
import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Topology.RestrictedAvoiding

theorem preserves_set_of_support {X : Type} [TopologicalSpace X]
    (A U T : Set X) (E : X ≃ₜ ↥(Tᶜ))
    (hA : closure U ⊆ A) (hfix : ∀ x, x ∉ U → (E x).val = x)
    (hsupp : ∀ x ∈ closure U, (E x).val ∈ closure U) (x : X) :
    (E x).val ∈ A ↔ x ∈ A := by
  by_cases hx : x ∈ closure U
  · exact iff_of_true (hA (hsupp x hx)) (hA hx)
  · rw [hfix x (fun hu => hx (subset_closure hu))]

/-- Both the forward map and its actual inverse are restricted to the same subset. -/
def restrictAvoiding {X : Type} [TopologicalSpace X]
    (A T : Set X) (E : X ≃ₜ ↥(Tᶜ))
    (hA : ∀ x, (E x).val ∈ A ↔ x ∈ A) : A ≃ₜ {x : A // x.val ∉ T} where
  toFun x := ⟨⟨(E x.val).val, (hA x.val).mpr x.property⟩, (E x.val).property⟩
  invFun y := ⟨E.symm ⟨y.val.val, y.property⟩, by
    have h := (hA (E.symm ⟨y.val.val, y.property⟩)).mp
    apply h
    simpa only [E.apply_symm_apply] using y.val.property⟩
  left_inv x := by
    apply Subtype.ext
    exact E.symm_apply_apply x.val
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun v : ↥(Tᶜ) => v.val)
      (E.apply_symm_apply ⟨y.val.val, y.property⟩)
    exact h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem restrictAvoiding_forward {X : Type} [TopologicalSpace X]
    (A T : Set X) (E : X ≃ₜ ↥(Tᶜ))
    (hA : ∀ x, (E x).val ∈ A ↔ x ∈ A) (x : A) :
    (restrictAvoiding A T E hA x).val.val = (E x.val).val := rfl

theorem restrictAvoiding_inverse {X : Type} [TopologicalSpace X]
    (A T : Set X) (E : X ≃ₜ ↥(Tᶜ))
    (hA : ∀ x, (E x).val ∈ A ↔ x ∈ A) (y : {x : A // x.val ∉ T}) :
    ((restrictAvoiding A T E hA).symm y).val = E.symm ⟨y.val.val, y.property⟩ := rfl

theorem preserves_set_of_fixed_complement {X : Type} [TopologicalSpace X]
    (A S : Set X) (E : X ≃ₜ S) (hfix : ∀ x, x ∉ A → (E x).val = x) (x : X) :
    (E x).val ∈ A ↔ x ∈ A := by
  constructor
  · intro hy
    by_contra hx
    exact hx (hfix x hx ▸ hy)
  · intro hx
    by_contra hy
    have he : E (E x).val = E x := Subtype.ext (hfix (E x).val hy)
    apply hy
    rw [E.injective he]
    exact hx

end WP.Topology.RestrictedAvoiding

namespace WP.Geometry.HyperbolicModel.FiniteCut.CuspPush

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCusps.PushIn
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "e" => finiteCutCoreDepth Δ F z hz

/-- The support remains strictly below the original cut-avoidance depth. -/
def outerDepth : ℝ := (e + finiteCutCuspDepth Δ F z hz) / 2

theorem outerDepth_bounds : 0 < e ∧ e < outerDepth Δ F z hz ∧
    outerDepth Δ F z hz < finiteCutCuspDepth Δ F z hz ∧
    outerDepth Δ F z hz < 1 / 4 := by
  have he := finiteCutCoreDepth_pos Δ F z hz
  have hd := finiteCutCuspDepth_pos Δ F z hz
  have ht := finiteCutCoreDepth_le_tail Δ F z hz
  have hq := finiteCutCuspDepth_lt_quarter Δ F z hz
  dsimp [outerDepth]
  exact ⟨he, by linarith, by linarith, by linarith⟩

theorem outer_support (c : ParabolicCuspClass Γ) :
    closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) ⊆ componentOrbitImage Δ F z := by
  have hb := outerDepth_bounds Δ F z hz
  rw [cuspClassRegionAt_representative]
  change closure (OrbitSurface.projection Γ '' displacementRegion
    (cuspClassPrimitive Γ c).val (outerDepth Δ F z hz)) ⊆ _
  rw [closure_cuspRegion Γ
    (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) _ (hb.1.trans hb.2.1)]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, (finiteCutCuspRegion_inside Δ F z hz (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property.1 (cuspClassPrimitive Γ c).property.2.1).2 ?_, rfl⟩
  change dist x (((cuspClassPrimitive Γ c).val : SL(2, ℝ)) • x) <
    2 * finiteCutCuspDepth Δ F z hz
  change dist x (((cuspClassPrimitive Γ c).val : SL(2, ℝ)) • x) ≤
    2 * outerDepth Δ F z hz at hx
  linarith [hb.2.2.1]

def singleAmbient (c : ParabolicCuspClass Γ) :
    OrbitSurface Γ ≃ₜ ↥((closure (cuspClassRegionAt Γ e c))ᶜ) :=
  (singleCuspPushInHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e (outerDepth Δ F z hz)
    (outerDepth_bounds Δ F z hz).1 (outerDepth_bounds Δ F z hz).2.1
    (outerDepth_bounds Δ F z hz).2.2.2).trans
      (Homeomorph.setCongr (congrArg (fun s : Set (OrbitSurface Γ) => (closure s)ᶜ)
        (cuspClassRegionAt_representative Γ e c).symm))

theorem singleAmbient_fixed (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∉ cuspClassRegionAt Γ (outerDepth Δ F z hz) c) :
    (singleAmbient Δ F z hz c x).val = x := by
  rw [cuspClassRegionAt_representative] at hx
  exact singleCuspPushInHomeomorph_fixed Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e (outerDepth Δ F z hz)
    (outerDepth_bounds Δ F z hz).1 (outerDepth_bounds Δ F z hz).2.1
    (outerDepth_bounds Δ F z hz).2.2.2 x hx

theorem singleAmbient_mem_closure_iff (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) :
    (singleAmbient Δ F z hz c x).val ∈
        closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) ↔
      x ∈ closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) := by
  rw [cuspClassRegionAt_representative]
  exact singleCuspPushInHomeomorph_mem_closure_iff Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e (outerDepth Δ F z hz)
    (outerDepth_bounds Δ F z hz).1 (outerDepth_bounds Δ F z hz).2.1
    (outerDepth_bounds Δ F z hz).2.2.2 x

theorem singleAmbient_preserves_piece (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) :
    (singleAmbient Δ F z hz c x).val ∈ imageDomain Γ C ↔ x ∈ imageDomain Γ C :=
  WP.Topology.RestrictedAvoiding.preserves_set_of_support (imageDomain Γ C)
    (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) _ (singleAmbient Δ F z hz c)
    (fun _ hx => Set.image_mono subset_closure (outer_support Δ F z hz c hx))
    (singleAmbient_fixed Δ F z hz c)
    (fun x hx => (singleAmbient_mem_closure_iff Δ F z hz c x).mpr hx) x

theorem singleAmbient_inverse_preserves_piece (c : ParabolicCuspClass Γ)
    (y : ↥((closure (cuspClassRegionAt Γ e c))ᶜ)) :
    (singleAmbient Δ F z hz c).symm y ∈ imageDomain Γ C ↔ y.val ∈ imageDomain Γ C := by
  have h := singleAmbient_preserves_piece Δ F z hz c
    ((singleAmbient Δ F z hz c).symm y)
  rw [(singleAmbient Δ F z hz c).apply_symm_apply] at h
  exact h.symm

def singleRestricted (c : ParabolicCuspClass Γ) :
    Space Γ C ≃ₜ {x : Space Γ C // x.val ∉ closure (cuspClassRegionAt Γ e c)} :=
  WP.Topology.RestrictedAvoiding.restrictAvoiding (imageDomain Γ C) _
    (singleAmbient Δ F z hz c) (singleAmbient_preserves_piece Δ F z hz c)

theorem singleRestricted_forward (c : ParabolicCuspClass Γ) (x : Space Γ C) :
    (singleRestricted Δ F z hz c x).val.val = (singleAmbient Δ F z hz c x.val).val := rfl

theorem singleRestricted_fixed (c : ParabolicCuspClass Γ) (x : Space Γ C)
    (hx : x.val ∉ cuspClassRegionAt Γ (outerDepth Δ F z hz) c) :
    (singleRestricted Δ F z hz c x).val = x :=
  Subtype.ext (singleAmbient_fixed Δ F z hz c x.val hx)

theorem singleRestricted_mem_closure_iff (c : ParabolicCuspClass Γ) (x : Space Γ C) :
    (singleRestricted Δ F z hz c x).val.val ∈
        closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) ↔
      x.val ∈ closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) :=
  singleAmbient_mem_closure_iff Δ F z hz c x.val

def outerTailPoint (c : ParabolicCuspClass Γ) :
    C(AddCircle (cuspClassShift Γ c) ×
      Ici (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz)), Space Γ C) where
  toFun r := ⟨(actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) (outerDepth Δ F z hz)
    ((outerDepth_bounds Δ F z hz).1.trans (outerDepth_bounds Δ F z hz).2.1)
    (outerDepth_bounds Δ F z hz).2.2.2 r).val, by
      apply Set.image_mono subset_closure
      apply outer_support Δ F z hz c
      rw [cuspClassRegionAt_representative]
      exact (actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
        (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
        (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) (outerDepth Δ F z hz)
        ((outerDepth_bounds Δ F z hz).1.trans (outerDepth_bounds Δ F z hz).2.1)
        (outerDepth_bounds Δ F z hz).2.2.2 r).property⟩
  continuous_toFun := by fun_prop

theorem outerTailPoint_mem (c : ParabolicCuspClass Γ)
    (r : AddCircle (cuspClassShift Γ c) ×
      Ici (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz))) :
    (outerTailPoint Δ F z hz c r).val ∈
      closure (cuspClassRegionAt Γ (outerDepth Δ F z hz) c) := by
  rw [cuspClassRegionAt_representative]
  exact (actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) (outerDepth Δ F z hz)
    ((outerDepth_bounds Δ F z hz).1.trans (outerDepth_bounds Δ F z hz).2.1)
    (outerDepth_bounds Δ F z hz).2.2.2 r).property

theorem singleAmbient_height (c : ParabolicCuspClass Γ)
    (r : AddCircle (cuspClassShift Γ c) ×
      Ici (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz))) :
    (singleAmbient Δ F z hz c (outerTailPoint Δ F z hz c r).val).val =
      actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
        (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
        (r.1, heightCompress (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz))
          (cuspCutHeight (cuspClassShift Γ c) e) r.2.val) :=
  singleCuspPushInHomeomorph_apply_tail Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e (outerDepth Δ F z hz)
    (outerDepth_bounds Δ F z hz).1 (outerDepth_bounds Δ F z hz).2.1
    (outerDepth_bounds Δ F z hz).2.2.2 r

end WP.Geometry.HyperbolicModel.FiniteCut.CuspPush
