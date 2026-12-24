import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Pullback of smooth alternating forms preserves smoothness. The proof
uses the bounded projection from multilinear to alternating maps. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators ContDiff

namespace WP.Geometry.Cohomology

variable {E F G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private def alternatizationCLM (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G →L[ℝ] E [⋀^Fin n]→L[ℝ] G := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] G :=
    { toFun := ContinuousMultilinearMap.alternatization
      map_add' := map_add ContinuousMultilinearMap.alternatization
      map_smul' := by
        intro c α
        apply ContinuousAlternatingMap.ext
        intro v
        change ContinuousMultilinearMap.alternatization (c • α) v =
          (c • ContinuousMultilinearMap.alternatization α) v
        simp only [ContinuousMultilinearMap.alternatization_apply_apply,
          _root_.smul_apply, ContinuousAlternatingMap.smul_apply,
          Finset.smul_sum, smul_comm c] }
  refine L.mkContinuous (Fintype.card (Equiv.Perm (Fin n)) : ℝ) fun α => ?_
  change ‖ContinuousMultilinearMap.alternatization α‖ ≤ _
  rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap,
    ContinuousMultilinearMap.alternatization_apply_toContinuousMultilinearMap]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • α.domDomCongr σ‖ := norm_sum_le _ _
    _ = _ := by
      have hNorm (σ : Equiv.Perm (Fin n)) : ‖Equiv.Perm.sign σ • α.domDomCongr σ‖ = ‖α‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul, ContinuousMultilinearMap.norm_domDomCongr]
        · rw [h, Units.neg_smul, one_smul, norm_neg, ContinuousMultilinearMap.norm_domDomCongr]
      simp only [hNorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem alternatizationCLM_toContinuousMultilinearMap {n : ℕ}
    (α : E [⋀^Fin n]→L[ℝ] G) :
    alternatizationCLM n α.toContinuousMultilinearMap =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) • α := by
  apply ContinuousAlternatingMap.ext
  intro v
  change ContinuousMultilinearMap.alternatization α.toContinuousMultilinearMap v = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply, ContinuousAlternatingMap.smul_apply]
  have hTerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm.sign σ • α (v ∘ σ) = α v := by
    change Equiv.Perm.sign σ • α.toAlternatingMap (v ∘ σ) = α.toAlternatingMap v
    rw [α.toAlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul]
    · simp [h, Units.neg_smul]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin n), α v := by
      exact Finset.sum_congr rfl fun σ _ => hTerm σ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℝ]

/-- Pullback by a varying smooth derivative sends smooth alternating forms to
smooth alternating forms on the same open set. -/
theorem contDiffOn_alternating_pullback {n : ℕ} {s : Set X}
    (a : X → E [⋀^Fin n]→L[ℝ] G) (f : X → F →L[ℝ] E)
    (ha : ContDiffOn ℝ ∞ a s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (f x)) s := by
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => F) (fun _ : Fin n => E) G
  have hM : ContDiffOn ℝ ∞ (fun x => M (fun _ => f x)) s :=
    M.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun _ => hf)
  let T : (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hA : ContDiffOn ℝ ∞ (fun x => (a x).toContinuousMultilinearMap) s :=
    T.contDiff.comp_contDiffOn ha
  have hComp : ContDiffOn ℝ ∞
      (fun x => ((a x).compContinuousLinearMap (f x)).toContinuousMultilinearMap) s :=
    hM.clm_apply hA
  let c : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAlt := (alternatizationCLM n).contDiff.comp_contDiffOn hComp
  apply (hAlt.const_smul c⁻¹).congr
  intro x _
  change (a x).compContinuousLinearMap (f x) =
    c⁻¹ • alternatizationCLM n ((a x).compContinuousLinearMap (f x)).toContinuousMultilinearMap
  rw [alternatizationCLM_toContinuousMultilinearMap, inv_smul_smul₀ hc]

end WP.Geometry.Cohomology
