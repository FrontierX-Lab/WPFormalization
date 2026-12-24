import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Geometry.SmallDisplacementCommute

/-! Positive trace lifts and normalized local frames for original
parabolic PSL holonomies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP.TraceCoordinates

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

private abbrev PositiveTraceLift := {A : SL(2, ℝ) | 0 < Matrix.trace A.val}

private def positiveTraceProjection : PositiveTraceLift → PSL2 := fun A => q A.val

private theorem positiveTraceProjection_embedding : IsOpenEmbedding positiveTraceProjection := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  · intro A B h
    change (A.val : PSL2) = (B.val : PSL2) at h
    rcases sl_mk_eq_sign A.val B.val h with he | he
    · exact Subtype.ext he
    · have hT := congrArg (fun X : SL(2, ℝ) => Matrix.trace X.val) he
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg] at hT
      have hA : 0 < Matrix.trace A.val.val := A.property
      have hB : 0 < Matrix.trace B.val.val := B.property
      exact False.elim (by linarith only [hA, hB, hT])
  · have hOpen : IsOpen (PositiveTraceLift : Set SL(2, ℝ)) :=
      isOpen_lt continuous_const
        Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace
    exact QuotientGroup.isOpenMap_coe.comp hOpen.isOpenMap_subtype_val

/-- Near a genuine parabolic, the original open projective quotient has
a local continuous lift with positive trace. -/
theorem exists_continuousAt_parabolic_SL_lift (g : PSL2) (hg : IsParabolicPSL g) :
    ∃ A : PSL2 → SL(2, ℝ), ContinuousAt A g ∧
      ∀ᶠ h in 𝓝 g, q (A h) = h ∧ 0 < Matrix.trace (A h).val := by
  classical
  let U := range positiveTraceProjection
  let e := positiveTraceProjection_embedding.isEmbedding.toHomeomorph
  have hU : IsOpen U := positiveTraceProjection_embedding.isOpen_range
  have hm : g ∈ U := by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
    have ht := (isParabolicPSL_iff_originalAbsoluteTrace g).mp hg |>.2
    rw [← hA, originalAbsoluteTrace_project] at ht
    have hne : Matrix.trace A.val ≠ 0 := by
      intro hz
      simp only [hz, abs_zero] at ht
      exact (by norm_num : (0 : ℝ) ≠ 2) ht
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hp : 0 < Matrix.trace (-A).val := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
        exact neg_pos.mpr hn
      exact ⟨⟨-A, hp⟩, (projective_class_neg_eq A).trans hA⟩
    · exact ⟨⟨A, hp⟩, hA⟩
  let A (h : PSL2) : SL(2, ℝ) := if hh : h ∈ U then (e.symm ⟨h, hh⟩).val else 1
  have hData (h : PSL2) (hh : h ∈ U) : q (A h) = h ∧ 0 < Matrix.trace (A h).val := by
    rw [show A h = (e.symm ⟨h, hh⟩).val from dite_eq_left hh]
    exact ⟨congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩), (e.symm ⟨h, hh⟩).property⟩
  have hC : ContinuousOn A U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hM : Continuous (fun h : U => (e.symm h).val) :=
      continuous_subtype_val.comp e.symm.continuous
    apply hM.congr
    intro h
    change (e.symm h).val = A h
    rw [show A h = (e.symm ⟨h, h.property⟩).val from dite_eq_left h.property]
  have hNear : ∀ᶠ h in 𝓝 g, h ∈ U := hU.mem_nhds hm
  exact ⟨A, hC.continuousAt (hU.mem_nhds hm), hNear.mono fun h hh => hData h hh⟩

end WP.V5.Local.BorderedSource
