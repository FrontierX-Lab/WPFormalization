import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceDensity

/-! Reindex the vertical sum by the actual sheets, with each support restriction explicit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



theorem sum_on_indices {I : Type} (a : I → ℕ) (ha : Function.Injective a)
    (f : Parameter → ℝ) (g : I → RealModel 1 → ℝ)
    (hf : ∀ i w, f (a i, w) = g i w) (hz : ∀ n ∉ Set.range a, ∀ w, f (n, w) = 0)
    (hi : ∀ i, Integrable (g i)) (hs : Summable fun i => ∫ w, ‖g i w‖) :
    Integrable f parameterMeasure ∧
    (∫ y, f y ∂parameterMeasure) = ∑' i, ∫ w, g i w := by
  let μ (n : ℕ) := (volume : Measure (RealModel 1)).map (Prod.mk n)
  have h₁ (n : ℕ) : Integrable f (μ n) := by
    unfold μ
    rw [ (measurableEmbedding_prodMk_left n).integrable_map_iff]
    by_cases h : n ∈ Set.range a
    · obtain ⟨i,rfl⟩ := h
      rw [show f ∘ Prod.mk (a i) = g i from funext (hf i)]
      exact hi i
    rw [show f ∘ Prod.mk n = 0 from funext (hz n h)]
    exact integrable_zero _ _ _
  have hnorm (n : ℕ) : (∫ y, ‖f y‖ ∂μ n) = ∫ w, ‖f (n, w)‖ :=
    (measurableEmbedding_prodMk_left n).integral_map _
  have hc (n : ℕ) : (∫ y, f y ∂μ n) = ∫ w, f (n, w) :=
    (measurableEmbedding_prodMk_left n).integral_map _
  have h₂ : Summable fun n => ∫ y, ‖f y‖ ∂μ n := by
    refine (ha.summable_iff (f := fun n => ∫ y, ‖f y‖ ∂μ n) ?_).mp ?_
    · intro n hn
      rw [hnorm]
      simp [hz n hn]
    · simpa only [Function.comp_def,hnorm,hf] using hs
  have H := integrable_sum_measure h₁ h₂
  refine ⟨H,(integral_sum_measure H).trans ?_⟩
  rw [← ha.tsum_eq (f := fun n => ∫ y, f y ∂μ n) (by
    intro n hn
    by_contra h
    apply hn
    change (∫ y, f y ∂μ n) = 0
    rw [hc]
    simp [hz n h])]
  apply tsum_congr
  intro i
  rw [hc]
  simp only [hf]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
