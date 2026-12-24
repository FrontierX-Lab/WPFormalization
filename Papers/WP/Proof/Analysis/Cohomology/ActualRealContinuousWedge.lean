import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorShuffleProduct
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The shuffle product of actual real forms is jointly bounded bilinear,
and hence has the genuine Fréchet product rule in every degree. -/

noncomputable section
set_option autoImplicit false

open Equiv
open scoped BigOperators TensorProduct

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def shuffleBound (p q : ℕ) : ℝ := Fintype.card (Perm.ModSumCongr (Fin p) (Fin q))

private theorem shuffleBound_nonneg (p q : ℕ) : 0 ≤ shuffleBound p q := Nat.cast_nonneg _

set_option maxHeartbeats 1200000 in
-- Estimate each actual summand by the two operator norms in its exact shuffle coordinates.
private theorem norm_realExteriorShuffleProduct_apply {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → E) :
    ‖actualRealExteriorShuffleProduct p q α.toAlternatingMap β.toAlternatingMap v‖ ≤
      shuffleBound p q * ‖α‖ * ‖β‖ * ∏ i, ‖v i‖ := by
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let term (s : Perm.ModSumCongr (Fin p) (Fin q)) : ℝ :=
    (LinearMap.mul' ℝ ℝ) ((AlternatingMap.domCoprod.summand
      α.toAlternatingMap β.toAlternatingMap s) (v ∘ e))
  have hTerm (s : Perm.ModSumCongr (Fin p) (Fin q)) :
      ‖term s‖ ≤ ‖α‖ * ‖β‖ * ∏ i, ‖v i‖ := by
    induction s using Quotient.inductionOn' with
    | _ σ =>
      let left : Fin p → E := fun i => v (e (σ (Sum.inl i)))
      let right : Fin q → E := fun j => v (e (σ (Sum.inr j)))
      have hNorm : ‖term (Quotient.mk'' σ)‖ = ‖α left‖ * ‖β right‖ := by
        simp only [term, AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
        change ‖(LinearMap.mul' ℝ ℝ) (Perm.sign σ • (α left ⊗ₜ[ℝ] β right))‖ = _
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h
        · rw [h, one_smul, LinearMap.mul'_apply, norm_mul]
        · rw [h, Units.neg_smul, one_smul, map_neg, norm_neg, LinearMap.mul'_apply, norm_mul]
      have hFactors : (∏ i, ‖left i‖) * (∏ j, ‖right j‖) = ∏ i, ‖v i‖ := by
        calc
          _ = ∏ k : Fin p ⊕ Fin q, ‖v (e (σ k))‖ :=
            (Fintype.prod_sum_type (fun k : Fin p ⊕ Fin q => ‖v (e (σ k))‖)).symm
          _ = _ := Equiv.prod_comp (σ.trans e) (fun i => ‖v i‖)
      rw [hNorm]
      calc
        _ ≤ (‖α‖ * ∏ i, ‖left i‖) * (‖β‖ * ∏ j, ‖right j‖) :=
          mul_le_mul (α.le_opNorm left) (β.le_opNorm right) (norm_nonneg _) (by positivity)
        _ = _ := by rw [← hFactors]; ring
  rw [actualRealExteriorShuffleProduct_apply, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  change ‖∑ s, term s‖ ≤ _
  calc
    _ ≤ ∑ s, ‖term s‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ _ : Perm.ModSumCongr (Fin p) (Fin q), (‖α‖ * ‖β‖ * ∏ i, ‖v i‖) :=
      Finset.sum_le_sum fun s _ => hTerm s
    _ = _ := by simp [shuffleBound, nsmul_eq_mul, mul_assoc]

private def realContinuousWedgeOf {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) : E [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  (actualRealExteriorShuffleProduct p q α.toAlternatingMap β.toAlternatingMap).mkContinuous
    (shuffleBound p q * ‖α‖ * ‖β‖) (norm_realExteriorShuffleProduct_apply α β)

private theorem realContinuousWedgeOf_norm {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    ‖realContinuousWedgeOf α β‖ ≤ shuffleBound p q * ‖α‖ * ‖β‖ := by
  exact AlternatingMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (shuffleBound_nonneg p q) (norm_nonneg _)) (norm_nonneg _))
    (norm_realExteriorShuffleProduct_apply α β)

/-- The actual shuffle product is a continuous bilinear operation on real alternating forms. -/
def actualRealContinuousWedge (p q : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ realContinuousWedgeOf
      (fun a a' b => by
        apply ContinuousAlternatingMap.toAlternatingMap_injective
        simp [realContinuousWedgeOf, AlternatingMap.mkContinuous, map_add, LinearMap.add_apply])
      (fun c a b => by
        apply ContinuousAlternatingMap.toAlternatingMap_injective
        simp [realContinuousWedgeOf, AlternatingMap.mkContinuous, map_smul, LinearMap.smul_apply])
      (fun a b b' => by
        apply ContinuousAlternatingMap.toAlternatingMap_injective
        simp [realContinuousWedgeOf, AlternatingMap.mkContinuous, map_add])
      (fun c a b => by
        apply ContinuousAlternatingMap.toAlternatingMap_injective
        simp [realContinuousWedgeOf, AlternatingMap.mkContinuous, map_smul]))
    (shuffleBound p q) realContinuousWedgeOf_norm

/-- Forgetting continuity retains the original real shuffle product exactly. -/
theorem actualRealContinuousWedge_toAlternatingMap {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    (actualRealContinuousWedge p q α β).toAlternatingMap =
      actualRealExteriorShuffleProduct p q α.toAlternatingMap β.toAlternatingMap := rfl

/-- Coordinate derivatives of the actual wedge are given by the true bilinear product rule. -/
theorem actualRealContinuousWedge_fderiv_apply {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p q : ℕ} (α : X → E [⋀^Fin p]→L[ℝ] ℝ)
    (β : X → E [⋀^Fin q]→L[ℝ] ℝ) {x : X}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (v : X) :
    fderiv ℝ (fun y => actualRealContinuousWedge p q (α y) (β y)) x v =
      actualRealContinuousWedge p q (α x) (fderiv ℝ β x v) +
        actualRealContinuousWedge p q (fderiv ℝ α x v) (β x) := by
  rw [(actualRealContinuousWedge p q).fderiv_of_bilinear hα hβ]
  rfl

end WP.Geometry.Cohomology
