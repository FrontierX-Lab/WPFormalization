import Math.Topology.ClosedTailPasting
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Geometry.HyperbolicCusps.PushIn

def heightCompress (A B y : ℝ) : ℝ :=
  A + (B - A) * (y - A) / ((B - A) + (y - A))

def heightExpand (A B z : ℝ) : ℝ :=
  A + (B - A) * (z - A) / (B - z)

theorem heightCompress_mem {A B y : ℝ} (hAB : A < B) (hy : A ≤ y) :
    heightCompress A B y ∈ Ico A B := by
  have hd : 0 < B - A := sub_pos.mpr hAB
  have hu : 0 ≤ y - A := sub_nonneg.mpr hy
  have hden : 0 < (B - A) + (y - A) := by positivity
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hd.le hu) hden.le)
  · dsimp [heightCompress]
    have hh : (B - A) * (y - A) / ((B - A) + (y - A)) < B - A := by
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    linarith

theorem heightExpand_mem {A B z : ℝ} (hz : z ∈ Ico A B) :
    heightExpand A B z ∈ Ici A := by
  have hd : 0 ≤ B - A := by linarith [hz.1, hz.2]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg hd (sub_nonneg.mpr hz.1)) (sub_pos.mpr hz.2).le)

theorem heightExpand_heightCompress {A B y : ℝ} (hAB : A < B) (hy : A ≤ y) :
    heightExpand A B (heightCompress A B y) = y := by
  have hden : (B - A) + (y - A) ≠ 0 := by
    have : 0 < (B - A) + (y - A) := by linarith
    exact ne_of_gt this
  have hcut : B - heightCompress A B y ≠ 0 :=
    ne_of_gt (sub_pos.mpr (heightCompress_mem hAB hy).2)
  have hpoly : -(A * B * 2) + A ^ 2 + B ^ 2 ≠ 0 := by
    have hh : 0 < (B - A) ^ 2 := sq_pos_of_pos (sub_pos.mpr hAB)
    nlinarith
  dsimp [heightExpand, heightCompress] at *
  field_simp
  linear_combination (y - A) * (mul_inv_cancel₀ hpoly)

theorem heightCompress_heightExpand {A B z : ℝ} (hAB : A < B) (hz : z ∈ Ico A B) :
    heightCompress A B (heightExpand A B z) = z := by
  have hden : B - z ≠ 0 := ne_of_gt (sub_pos.mpr hz.2)
  have hnew : (B - A) + (heightExpand A B z - A) ≠ 0 := by
    have : 0 < (B - A) + (heightExpand A B z - A) := by
      have hm : A ≤ heightExpand A B z := heightExpand_mem hz
      linarith
    exact ne_of_gt this
  have hpoly : -(A * B * 2) + A ^ 2 + B ^ 2 ≠ 0 := by
    have hh : 0 < (B - A) ^ 2 := sq_pos_of_pos (sub_pos.mpr hAB)
    nlinarith
  dsimp [heightCompress, heightExpand] at *
  field_simp
  linear_combination (z - A) * (mul_inv_cancel₀ hpoly)

/-- A true two-sided homeomorphism of the complete height ray onto the half-open band. -/
def heightRayStripHomeomorph (A B : ℝ) (hAB : A < B) : Ici A ≃ₜ Ico A B where
  toFun y := ⟨heightCompress A B y.val, heightCompress_mem hAB y.property⟩
  invFun z := ⟨heightExpand A B z.val, heightExpand_mem z.property⟩
  left_inv y := Subtype.ext (heightExpand_heightCompress hAB y.property)
  right_inv z := Subtype.ext (heightCompress_heightExpand hAB z.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.add
    apply Continuous.div
    · exact continuous_const.mul (continuous_subtype_val.sub continuous_const)
    · exact continuous_const.add (continuous_subtype_val.sub continuous_const)
    · intro y
      have hy : A ≤ y.val := y.property
      have hh : 0 < (B - A) + (y.val - A) := by linarith
      exact ne_of_gt hh
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_const.add
    apply Continuous.div
    · exact continuous_const.mul (continuous_subtype_val.sub continuous_const)
    · exact continuous_const.sub continuous_subtype_val
    · intro z
      exact ne_of_gt (sub_pos.mpr z.property.2)

@[simp] theorem heightRayStripHomeomorph_apply (A B : ℝ) (hAB : A < B) (y : Ici A) :
    (heightRayStripHomeomorph A B hAB y).val = heightCompress A B y.val := rfl

@[simp] theorem heightCompress_base (A B : ℝ) : heightCompress A B A = A := by
  simp [heightCompress]

@[simp] theorem heightExpand_base (A B : ℝ) : heightExpand A B A = A := by
  simp [heightExpand]


section Pasting

variable {X : Type*} [TopologicalSpace X] (U T : Set X)
    (e : closure U ≃ₜ {x : X // x ∈ closure U ∧ x ∉ T})

def tailForward (x : X) : X := by
  classical
  exact if hx : x ∈ closure U then (e ⟨x, hx⟩).val else x

def tailInverse (x : ↥(Tᶜ)) : X := by
  classical
  exact if hx : x.val ∈ closure U then (e.symm ⟨x.val, hx, x.property⟩).val else x.val

theorem tailForward_fixed
    (hfix : ∀ x : closure U, x.val ∉ U → (e x).val = x.val)
    (x : X) (hx : x ∉ U) : tailForward U T e x = x := by
  classical
  by_cases hc : x ∈ closure U
  · exact (dite_eq_left hc).trans (hfix ⟨x, hc⟩ hx)
  · exact dite_eq_right hc

theorem tailForward_not_mem (hTU : T ⊆ U) (x : X) : tailForward U T e x ∉ T := by
  classical
  by_cases hc : x ∈ closure U
  · rw [tailForward, dite_eq_left hc]
    exact (e ⟨x, hc⟩).property.2
  · rw [tailForward, dite_eq_right hc]
    exact fun hx => hc (subset_closure (hTU hx))

theorem tailForward_mem_closure_iff (x : X) :
    tailForward U T e x ∈ closure U ↔ x ∈ closure U := by
  classical
  by_cases hc : x ∈ closure U
  · rw [tailForward, dite_eq_left hc]
    exact iff_of_true (e ⟨x, hc⟩).property.1 hc
  · rw [tailForward, dite_eq_right hc]

theorem tailInverse_fixed
    (hfix : ∀ x : closure U, x.val ∉ U → (e x).val = x.val)
    (x : ↥(Tᶜ)) (hx : x.val ∉ U) : tailInverse U T e x = x.val := by
  classical
  by_cases hc : x.val ∈ closure U
  · rw [tailInverse, dite_eq_left hc]
    have he : e ⟨x.val, hc⟩ = ⟨x.val, hc, x.property⟩ := Subtype.ext (hfix ⟨x.val, hc⟩ hx)
    have hh := congrArg e.symm he
    rw [e.symm_apply_apply] at hh
    exact congrArg Subtype.val hh.symm
  · exact dite_eq_right hc

theorem tailForward_continuous (hU : IsOpen U)
    (hfix : ∀ x : closure U, x.val ∉ U → (e x).val = x.val) :
    Continuous (tailForward U T e) := by
  have hC : ContinuousOn (tailForward U T e) (closure U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (closure U).domRestrict (tailForward U T e) = fun x => (e x).val := by
      funext x
      exact dite_eq_left x.property
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  have hK : ContinuousOn (tailForward U T e) Uᶜ := by
    apply continuous_id.continuousOn.congr
    intro x hx
    exact tailForward_fixed U T e hfix x hx
  have hc := hC.union_of_isClosed hK isClosed_closure hU.isClosed_compl
  have hcover : closure U ∪ Uᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ U
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  rw [hcover] at hc
  exact continuousOn_univ.mp hc

theorem tailInverse_continuous (hU : IsOpen U)
    (hfix : ∀ x : closure U, x.val ∉ U → (e x).val = x.val) :
    Continuous (tailInverse U T e) := by
  have hC : ContinuousOn (tailInverse U T e)
      ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' closure U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' closure U).domRestrict (tailInverse U T e) =
        fun x => (e.symm ⟨x.val.val, x.property, x.val.property⟩).val := by
      funext x
      exact dite_eq_left x.property
    rw [heq]
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hK : ContinuousOn (tailInverse U T e)
      ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' Uᶜ) := by
    apply continuous_subtype_val.continuousOn.congr
    intro x hx
    exact tailInverse_fixed U T e hfix x hx
  have hc := hC.union_of_isClosed hK (isClosed_closure.preimage continuous_subtype_val)
    (hU.isClosed_compl.preimage continuous_subtype_val)
  have hcover : ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' closure U) ∪
      ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' Uᶜ) = univ := by
    ext x
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x.val ∈ U
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  rw [hcover] at hc
  exact continuousOn_univ.mp hc

/-- Glue an already constructed closed-tail coordinate homeomorphism to the identity.
Both directions are pasted on their actual closed covers; no global inverse is assumed. -/
def closedTailPushInHomeomorph (hU : IsOpen U) (hTU : T ⊆ U)
    (hfix : ∀ x : closure U, x.val ∉ U → (e x).val = x.val) : X ≃ₜ ↥(Tᶜ) where
  toFun x := ⟨tailForward U T e x, tailForward_not_mem U T e hTU x⟩
  invFun := tailInverse U T e
  left_inv x := by
    classical
    by_cases hx : x ∈ closure U
    · simp only [tailInverse, tailForward, dite_eq_left hx]
      rw [dite_eq_left (e ⟨x, hx⟩).property.1]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    · simp only [tailInverse, tailForward, dite_eq_right hx]
  right_inv x := by
    classical
    apply Subtype.ext
    by_cases hx : x.val ∈ closure U
    · simp only [tailInverse, tailForward, dite_eq_left hx]
      rw [dite_eq_left (e.symm ⟨x.val, hx, x.property⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hx, x.property⟩)
    · simp only [tailInverse, tailForward, dite_eq_right hx]
  continuous_toFun := (tailForward_continuous U T e hU hfix).subtype_mk _
  continuous_invFun := tailInverse_continuous U T e hU hfix

end Pasting

end WP.Geometry.HyperbolicCusps.PushIn
