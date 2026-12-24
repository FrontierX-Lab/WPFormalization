import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps.DepthTransport

/-- A positive affine height map, fixing the outer base. -/
def rayScale (A k y : ℝ) : ℝ := A + k * (y - A)

/-- Both maps act on the entire closed unbounded ray. -/
def rayScaleHomeomorph (A k : ℝ) (hk : 0 < k) : Ici A ≃ₜ Ici A where
  toFun y := ⟨rayScale A k y, by
    exact le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr y.property))⟩
  invFun y := ⟨rayScale A k⁻¹ y, by
    dsimp [rayScale]
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hk).le (sub_nonneg.mpr y.property))⟩
  left_inv y := by
    apply Subtype.ext
    simp [rayScale, ne_of_gt hk]
  right_inv y := by
    apply Subtype.ext
    simp [rayScale, ne_of_gt hk]
  continuous_toFun := by dsimp [rayScale]; fun_prop
  continuous_invFun := by dsimp [rayScale]; fun_prop

@[simp] theorem rayScale_base (A k : ℝ) : rayScale A k A = A := by simp [rayScale]

/-- Its chosen positive slope carries exactly one original cut to the new cut. -/
theorem rayScale_cut (A B D : ℝ) (hAB : A < B) :
    rayScale A ((D - A) / (B - A)) B = D := by
  dsimp [rayScale]
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hAB))]
  ring

theorem rayScale_le_cut_iff (A B D y : ℝ) (hAB : A < B) (hAD : A < D) :
    rayScale A ((D - A) / (B - A)) y ≤ D ↔ y ≤ B := by
  have hp : 0 < (D - A) / (B - A) := div_pos (sub_pos.mpr hAD) (sub_pos.mpr hAB)
  calc
    _ ↔ rayScale A ((D - A) / (B - A)) y ≤
        rayScale A ((D - A) / (B - A)) B := by rw [rayScale_cut A B D hAB]
    _ ↔ y ≤ B := by
      dsimp [rayScale]
      exact (add_le_add_iff_left A).trans
        ((mul_le_mul_iff_right₀ hp).trans (sub_le_sub_iff_right A))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (e δ η : ℝ) (hδ : 0 < δ) (hδe : δ ≤ e) (heη : e < η) (hη : η < 1 / 4)

local notation "A" => cuspCutHeight q η
local notation "B" => cuspCutHeight q e
local notation "D" => cuspCutHeight q δ
local notation "k" => (D - A) / (B - A)
local notation "U" => cuspRegion Γ η γ
local notation "E" => actualClosedTailHomeomorph Γ γ hγ P q hform hq η
  (lt_trans (lt_of_lt_of_le hδ hδe) heη) hη

include hq hδ hδe heη in
lemma depthSlope_pos : 0 < k :=
  div_pos (sub_pos.mpr (cuspCutHeight_strictAnti q hq hδ (hδe.trans_lt heη)))
    (sub_pos.mpr (cuspCutHeight_strictAnti q hq (hδ.trans_le hδe) heη))

/-- The original signed cylinder is conjugated by a real positive height rescaling. -/
def closedTailDepthHomeomorph : closure U ≃ₜ closure U :=
  (E).symm.trans ((Homeomorph.prodCongr (Homeomorph.refl (AddCircle q))
    (rayScaleHomeomorph A k (depthSlope_pos q hq e δ η hδ hδe heη))).trans E)

theorem closedTailDepthHomeomorph_fixed (x : closure U) (hx : x.val ∉ U) :
    (closedTailDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη x).val = x.val := by
  let r := (E).symm x
  have hn : ¬A < r.2.val := by
    intro hh
    have hm := (actualClosedTailHomeomorph_mem Γ γ hγ P q hform hq η
      ((hδ.trans_le hδe).trans heη) hη r).mpr hh
    exact hx (by simpa only [r, Homeomorph.apply_symm_apply] using hm)
  have hr : r.2.val = A := le_antisymm (le_of_not_gt hn) r.2.property
  have heq : (Homeomorph.prodCongr (Homeomorph.refl (AddCircle q))
      (rayScaleHomeomorph A k (depthSlope_pos q hq e δ η hδ hδe heη))) r = r := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change rayScale A k r.2.val = r.2.val
      rw [hr, rayScale_base]
  change (E ((Homeomorph.prodCongr _ _) r)).val = x.val
  rw [heq]
  exact congrArg Subtype.val ((E).apply_symm_apply x)

/-- Paste the actual two-sided closed-tail map to the identity on its true complement. -/
def singleCuspDepthHomeomorph : OrbitSurface Γ ≃ₜ OrbitSurface Γ :=
  let H := closedTailDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη
  let E0 : closure U ≃ₜ {x : OrbitSurface Γ // x ∈ closure U ∧ x ∉ (∅ : Set (OrbitSurface Γ))} :=
    H.trans (Homeomorph.setCongr (by
      ext x
      exact ⟨fun hx => ⟨hx, by simp⟩, fun hx => hx.1⟩))
  (PushIn.closedTailPushInHomeomorph U ∅ E0 (isOpen_cuspRegion Γ η γ)
    (empty_subset _) (closedTailDepthHomeomorph_fixed Γ γ hγ P q hform hq e δ η
      hδ hδe heη hη)).trans
    ((Homeomorph.setCongr (compl_empty : (∅ : Set (OrbitSurface Γ))ᶜ = univ)).trans
      (Homeomorph.Set.univ (OrbitSurface Γ)))

theorem singleCuspDepthHomeomorph_fixed (x : OrbitSurface Γ) (hx : x ∉ U) :
    singleCuspDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη x = x := by
  exact PushIn.tailForward_fixed U ∅ _
    (closedTailDepthHomeomorph_fixed Γ γ hγ P q hform hq e δ η hδ hδe heη hη) x hx

theorem singleCuspDepthHomeomorph_mem_closure_iff (x : OrbitSurface Γ) :
    singleCuspDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη x ∈ closure U ↔
      x ∈ closure U :=
  PushIn.tailForward_mem_closure_iff U ∅ _ x

/-- Whole signed-period coordinate formula, not just the cut endpoint. -/
theorem singleCuspDepthHomeomorph_apply_tail (r : AddCircle q × Ici A) :
    singleCuspDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη (E r).val =
      actualCylinderInclusion Γ γ P q hform (r.1, rayScale A k r.2.val) := by
  change PushIn.tailForward U ∅ _ (E r).val = _
  rw [PushIn.tailForward, dite_eq_left (E r).property]
  change (E ((Homeomorph.prodCongr _ _) ((E).symm (E r)))).val = _
  rw [(E).symm_apply_apply]
  rfl

/-- Exact core membership on the entire outer closed tail. -/
theorem singleCuspDepthHomeomorph_core_iff (x : OrbitSurface Γ) (hx : x ∈ closure U) :
    singleCuspDepthHomeomorph Γ γ hγ P q hform hq e δ η hδ hδe heη hη x ∈
      deepParabolicTruncation Γ δ ↔ x ∈ deepParabolicTruncation Γ e := by
  obtain ⟨r, hr⟩ := (E).surjective ⟨x, hx⟩
  have hv : (E r).val = x := congrArg Subtype.val hr
  rw [← hv, singleCuspDepthHomeomorph_apply_tail]
  have hA : cuspCutHeight q (1 / 4) < A :=
    cuspCutHeight_strictAnti q hq ((hδ.trans_le hδe).trans heη) hη
  have hR : A ≤ rayScale A k r.2.val :=
    (rayScaleHomeomorph A k (depthSlope_pos q hq e δ η hδ hδe heη) r.2).property
  rw [actualClosedTailHomeomorph_coe]
  have h1 := actualCylinderInclusion_mem_core_iff Γ γ hγ P q hform hq δ hδ
    (hδe.trans_lt (heη.trans hη)) (r.1, rayScale A k r.2.val) (hA.trans_le hR)
  have h2 := actualCylinderInclusion_mem_core_iff Γ γ hγ P q hform hq e
    (hδ.trans_le hδe) (heη.trans hη) (r.1, r.2.val) (hA.trans_le r.2.property)
  exact h1.trans ((rayScale_le_cut_iff A B D r.2.val
    (cuspCutHeight_strictAnti q hq (hδ.trans_le hδe) heη)
    (cuspCutHeight_strictAnti q hq hδ (hδe.trans_lt heη))).trans h2.symm)

end WP.Geometry.HyperbolicCusps.DepthTransport
