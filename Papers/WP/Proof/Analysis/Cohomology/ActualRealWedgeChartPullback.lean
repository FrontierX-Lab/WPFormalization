import Papers.WP.Proof.Analysis.Cohomology.ActualRealContinuousWedge
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Pullback and regularity of the actual real wedge on chart changes. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.Geometry.Cohomology

set_option maxHeartbeats 650000 in
-- Compare the same true permutation representative on both sides of the pullback.
/-- The original real shuffle product commutes with simultaneous linear pullback. -/
theorem actualRealExteriorShuffleProduct_compLinearMap
    {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p q : ℕ} (L : F →ₗ[ℝ] E) (a : E [⋀^Fin p]→ₗ[ℝ] ℝ) (b : E [⋀^Fin q]→ₗ[ℝ] ℝ) :
    actualRealExteriorShuffleProduct p q (a.compLinearMap L) (b.compLinearMap L) =
      (actualRealExteriorShuffleProduct p q a b).compLinearMap L := by
  apply AlternatingMap.ext
  intro v
  simp only [actualRealExteriorShuffleProduct_apply, AlternatingMap.compLinearMap_apply,
    AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, AlternatingMap.compLinearMap_apply, Function.comp_def]

/-- The genuine bounded wedge of alternating forms commutes with pullback on each chart. -/
theorem actualRealContinuousWedge_compContinuousLinearMap
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    (L : F →L[ℝ] E) (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    actualRealContinuousWedge p q (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) =
      (actualRealContinuousWedge p q α β).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [actualRealContinuousWedge_toAlternatingMap]
  change actualRealExteriorShuffleProduct p q
      (α.toAlternatingMap.compLinearMap L.toLinearMap)
      (β.toAlternatingMap.compLinearMap L.toLinearMap) =
    (actualRealContinuousWedge p q α β).toAlternatingMap.compLinearMap L.toLinearMap
  rw [actualRealContinuousWedge_toAlternatingMap]
  exact actualRealExteriorShuffleProduct_compLinearMap L.toLinearMap
    α.toAlternatingMap β.toAlternatingMap

/-- The chart pullback by a map with actual Fréchet derivative preserves the wedge at each point. -/
theorem actualRealContinuousWedge_pullback_at
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    (f : F → E) (α : E → E [⋀^Fin p]→L[ℝ] ℝ) (β : E → E [⋀^Fin q]→L[ℝ] ℝ) (x : F) :
    actualRealContinuousWedge p q
        ((α (f x)).compContinuousLinearMap (fderiv ℝ f x))
        ((β (f x)).compContinuousLinearMap (fderiv ℝ f x)) =
      (actualRealContinuousWedge p q (α (f x)) (β (f x))).compContinuousLinearMap (fderiv ℝ f x) :=
  actualRealContinuousWedge_compContinuousLinearMap (fderiv ℝ f x) (α (f x)) (β (f x))

/-- Actual smooth chart forms have a smooth wedge, in every degree. -/
theorem actualRealContinuousWedge_contDiff {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℕ} {r : WithTop ℕ∞}
    (α : F → E [⋀^Fin p]→L[ℝ] ℝ) (β : F → E [⋀^Fin q]→L[ℝ] ℝ)
    (hα : ContDiff ℝ r α) (hβ : ContDiff ℝ r β) :
    ContDiff ℝ r (fun x => actualRealContinuousWedge p q (α x) (β x)) :=
  let W : (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ]
      (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ) := actualRealContinuousWedge p q
  have hW : ContDiff ℝ r (fun x => W (α x)) := W.contDiff.fun_comp hα
  hW.clm_apply hβ

end WP.Geometry.Cohomology
