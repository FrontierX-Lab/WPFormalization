import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Convex

/-! The three separated topological annuli in the fixed twice-punctured plane
provide a compact complement and cyclic original based groups. -/

noncomputable section
set_option autoImplicit false

open Set Function Metric WP.V5.Local.FN WP.ComplexPhaseHomotopy

namespace WP.V5.Spectral.Classical

private def cuspEnd (c : ℂ) : Set PantsInterior := {z | dist z.val c < 1 / 4}
private def infinityEnd : Set PantsInterior := {z | 4 < ‖z.val‖}

private def puncturedBallPantsHomeomorph (c : ℂ) (hc : c = 0 ∨ c = 1) : PuncturedComplex ≃ₜ cuspEnd c := by
  let f := OpenPartialHomeomorph.univBall (E := ℂ) c (1 / 4 : ℝ)
  let source : ℂ ≃ₜ f.source := (Homeomorph.Set.univ ℂ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c (1 / 4 : ℝ)).symm)
  let target : f.target ≃ₜ ball c (1 / 4 : ℝ) := Homeomorph.setCongr
    (OpenPartialHomeomorph.univBall_target c (by norm_num : 0 < (1 / 4 : ℝ)))
  let e := source.trans (f.toHomeomorphSourceTarget.trans target)
  have he0 : (e 0).val = c := OpenPartialHomeomorph.univBall_apply_zero c (1 / 4 : ℝ)
  have he (z : ℂ) : z ≠ 0 ↔ (e z).val ≠ c := by
    constructor
    · intro hz h
      exact hz (e.injective (Subtype.ext (h.trans he0.symm)))
    · intro hz h
      exact hz (h.symm ▸ he0)
  have hAvoid (z : ball c (1 / 4 : ℝ)) (hz : z.val ≠ c) : z.val ≠ 0 ∧ z.val ≠ 1 := by
    rcases hc with h | h
    · subst c
      refine ⟨hz, ?_⟩
      intro he
      have ht : dist z.val 0 < (1 / 4 : ℝ) := z.property
      rw [he, dist_zero_right, norm_one] at ht
      norm_num at ht
    · subst c
      refine ⟨?_, hz⟩
      intro he
      have ht : dist z.val 1 < (1 / 4 : ℝ) := z.property
      rw [he, dist_zero_left, norm_one] at ht
      norm_num at ht
  have hBack (z : cuspEnd c) : z.val.val ≠ c := by
    rcases hc with h | h
    · exact h.symm ▸ z.val.property.1
    · exact h.symm ▸ z.val.property.2
  refine (e.subtype (q := fun z => z.val ≠ c) he).trans ?_
  exact {
    toFun := fun z => ⟨⟨z.val.val, hAvoid z.val z.property⟩, z.val.property⟩
    invFun := fun z => ⟨⟨z.val.val, z.property⟩, hBack z⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z => hAvoid z.val z.property)).subtype_mk (fun z => z.val.property)
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z => z.property)).subtype_mk hBack }

private theorem pantsInv_mem (z : PantsInterior) : z.val⁻¹ ≠ 0 ∧ z.val⁻¹ ≠ 1 :=
  ⟨inv_ne_zero z.property.1, fun h => z.property.2 (inv_eq_one.mp h)⟩

private def pantsInversion : PantsInterior ≃ₜ PantsInterior where
  toFun z := ⟨z.val⁻¹, pantsInv_mem z⟩
  invFun z := ⟨z.val⁻¹, pantsInv_mem z⟩
  left_inv z := Subtype.ext (inv_inv _)
  right_inv z := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_subtype_val.inv₀ fun z : PantsInterior => z.property.1).subtype_mk pantsInv_mem
  continuous_invFun := (continuous_subtype_val.inv₀ fun z : PantsInterior => z.property.1).subtype_mk pantsInv_mem

private def infinityEndToCuspEnd : infinityEnd ≃ₜ cuspEnd 0 :=
  pantsInversion.subtype (fun z => by
    change 4 < ‖z.val‖ ↔ dist z.val⁻¹ 0 < (1 / 4 : ℝ)
    rw [dist_zero_right, norm_inv, inv_eq_one_div,
      div_lt_div_iff₀ (norm_pos_iff.mpr z.property.1) (by norm_num : 0 < (4 : ℝ)), one_mul, one_mul])

private def threePantsEnds : Fin 3 → Set PantsInterior :=
  ![cuspEnd 0, cuspEnd 1, infinityEnd]

private def threePantsEndsHomeomorph (i : Fin 3) : PuncturedComplex ≃ₜ threePantsEnds i := by
  induction i using Fin.cases with
  | zero => exact puncturedBallPantsHomeomorph 0 (Or.inl rfl)
  | succ i =>
    induction i using Fin.cases with
    | zero => exact puncturedBallPantsHomeomorph 1 (Or.inr rfl)
    | succ i =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact (puncturedBallPantsHomeomorph 0 (Or.inl rfl)).trans infinityEndToCuspEnd.symm

private theorem threePantsEnds_open (i : Fin 3) : IsOpen (threePantsEnds i) := by
  fin_cases i
  · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · exact isOpen_lt continuous_const continuous_subtype_val.norm

private theorem disjoint_cuspEnds : Disjoint (cuspEnd 0) (cuspEnd 1) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : dist p.val 0 < (1 / 4 : ℝ) := hp
  have hq' : dist p.val 1 < (1 / 4 : ℝ) := hq
  have hD : (1 : ℝ) ≤ dist p.val 0 + dist p.val 1 := by
    simpa [dist_comm (0 : ℂ) p.val] using dist_triangle (0 : ℂ) p.val 1
  linarith

private theorem disjoint_cuspEnd_infinity (c : ℂ) (hc : ‖c‖ ≤ 1) : Disjoint (cuspEnd c) infinityEnd := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : dist p.val c < (1 / 4 : ℝ) := hp
  have hq' : (4 : ℝ) < ‖p.val‖ := hq
  have hD := dist_triangle p.val c 0
  rw [dist_zero_right, dist_zero_right] at hD
  linarith

private theorem threePantsEnds_pairwise_disjoint : Pairwise (Disjoint on threePantsEnds) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact disjoint_cuspEnds
  · exact disjoint_cuspEnd_infinity 0 (by simp)
  · exact disjoint_cuspEnds.symm
  · exact (h rfl).elim
  · exact disjoint_cuspEnd_infinity 1 (by simp)
  · exact (disjoint_cuspEnd_infinity 0 (by simp)).symm
  · exact (disjoint_cuspEnd_infinity 1 (by simp)).symm
  · exact (h rfl).elim

private theorem threePantsEnds_compact_complement : IsCompact (⋃ i, threePantsEnds i)ᶜ := by
  let K : Set ℂ := {z | ‖z‖ ≤ 4} ∩ {z | (1 / 4 : ℝ) ≤ dist z 0} ∩ {z | (1 / 4 : ℝ) ≤ dist z 1}
  have hK : IsCompact K := by
    have hBall : IsCompact {z : ℂ | ‖z‖ ≤ 4} := by
      have hEq : {z : ℂ | ‖z‖ ≤ 4} = closedBall (0 : ℂ) 4 := by
        ext z
        change ‖z‖ ≤ 4 ↔ dist z 0 ≤ 4
        rw [dist_zero_right]
      rw [hEq]
      exact isCompact_closedBall _ _
    exact (hBall.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hImage : (Subtype.val : PantsInterior → ℂ) '' (⋃ i, threePantsEnds i)ᶜ = K := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h0 : p ∉ threePantsEnds 0 := fun h => hp (mem_iUnion.mpr ⟨0, h⟩)
      have h1 : p ∉ threePantsEnds 1 := fun h => hp (mem_iUnion.mpr ⟨1, h⟩)
      have h2 : p ∉ threePantsEnds 2 := fun h => hp (mem_iUnion.mpr ⟨2, h⟩)
      change ¬ dist p.val 0 < (1 / 4 : ℝ) at h0
      change ¬ dist p.val 1 < (1 / 4 : ℝ) at h1
      change ¬ (4 : ℝ) < ‖p.val‖ at h2
      change (‖p.val‖ ≤ 4 ∧ (1 / 4 : ℝ) ≤ dist p.val 0) ∧ (1 / 4 : ℝ) ≤ dist p.val 1
      exact ⟨⟨le_of_not_gt h2, le_of_not_gt h0⟩, le_of_not_gt h1⟩
    · rintro ⟨⟨h2, h0⟩, h1⟩
      change ‖z‖ ≤ 4 at h2
      change (1 / 4 : ℝ) ≤ dist z 0 at h0
      change (1 / 4 : ℝ) ≤ dist z 1 at h1
      have hz : z ≠ 0 ∧ z ≠ 1 := by
        constructor
        · intro h
          rw [h, dist_self] at h0
          norm_num at h0
        · intro h
          rw [h, dist_self] at h1
          norm_num at h1
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      intro hr
      obtain ⟨j, hj⟩ := mem_iUnion.mp hr
      fin_cases j
      · change dist z 0 < (1 / 4 : ℝ) at hj
        exact (not_lt_of_ge h0) hj
      · change dist z 1 < (1 / 4 : ℝ) at hj
        exact (not_lt_of_ge h1) hj
      · change (4 : ℝ) < ‖z‖ at hj
        exact (not_lt_of_ge h2) hj
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [hImage]
  exact hK

/-- The original pants topology alone gives three disjoint open annuli with a
compact complement. The annuli are exhibited by homeomorphisms to the literal
punctured complex plane used in the based winding theorem. -/
theorem pantsInterior_three_annular_ends :
    ∃ U : Fin 3 → Set PantsInterior,
      (∀ i, IsOpen (U i)) ∧ Pairwise (Disjoint on U) ∧ IsCompact (⋃ i, U i)ᶜ ∧
      ∀ i, Nonempty (PuncturedComplex ≃ₜ U i) :=
  ⟨threePantsEnds, threePantsEnds_open, threePantsEnds_pairwise_disjoint,
    threePantsEnds_compact_complement, fun i => ⟨threePantsEndsHomeomorph i⟩⟩

end WP.V5.Spectral.Classical
