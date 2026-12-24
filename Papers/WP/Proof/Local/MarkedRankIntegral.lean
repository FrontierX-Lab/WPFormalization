import Papers.WP.Proof.Local.MarkedRankEvaluation

/-! Integral replacement with bounded multipliers on the actual marked word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

def rankFactor (b : J → ℝ) (x : J → I) (N : ℕ) (w : Word) : ℂ :=
  gaussFactor (rankQuad b x N w)

theorem rankFactor_norm (b : J → ℝ) (x : J → I) (N : ℕ) (w : Word) :
    ‖rankFactor b x N w‖ ≤ 1 := by
  rw [rankFactor,Complex.norm_real,Real.norm_eq_abs]
  exact gaussFactor_bound _

theorem word_integrable {μ : Measure FiniteTree} [IsFiniteMeasure μ] (z : Word → ℂ)
    (hz : ∀ w, ‖z w‖ ≤ 1) : Integrable (fun t => z (ordinaryMarkedWordReadout t)) μ :=
  Integrable.of_bound ((measurable_of_countable z).comp
    measurable_ordinaryMarkedWordReadout).aestronglyMeasurable 1 (ae_of_all _ fun _ => hz _)

theorem rank_integral_eq (b : J → ℝ) (x : J → I) (N : ℕ)
    (z : Word → ℂ) (hz : ∀ w, ‖z w‖ ≤ 1) (hn : 0 < N) :
    let μ := ChildLaw.conditionedChild N
    (∫ t, z (ordinaryMarkedWordReadout t) * rankPhase b x N t ∂μ) -
      (∫ t, z (ordinaryMarkedWordReadout t) *
        rankTarget b x (originalOrdinaryTreeArityPath t) ∂μ) =
      (∫ t, rankDiff (fun _ => rankWeight b N) (fun w j => index w (x j)) z t ∂μ) +
      (∫ t, kernelDiff b x N z t ∂μ) := by
  intro μ
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ hn
  let Z (t : FiniteTree) := z (ordinaryMarkedWordReadout t)
  let M (t : FiniteTree) := rankFactor b x N (ordinaryMarkedWordReadout t)
  let V (t : FiniteTree) := rankTarget b x (originalOrdinaryTreeArityPath t)
  have h₁ : Integrable (fun t => Z t * rankPhase b x N t) μ := by
    have hm : Measurable Z := (measurable_of_countable z).comp measurable_ordinaryMarkedWordReadout
    apply Integrable.of_bound (hm.mul (measurable_rankPhase _ _ _)).aestronglyMeasurable 1
    exact ae_of_all _ fun t => by
      rw [Pi.mul_apply,norm_mul,rankPhase_norm,mul_one]; exact hz _
  have h₂ : Integrable (fun t => Z t * M t) μ := word_integrable
    (fun w => z w * rankFactor b x N w) fun w => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (rankFactor_norm _ _ _ _)
  have h₃ : Integrable (fun t => Z t * V t) μ := word_integrable
    (fun w => z w * rankTarget b x (wordArity w)) fun w => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (rankTarget_norm _ _ _)
  rw [← sub_add_sub_cancel _ (∫ t, Z t * M t ∂μ) _,← integral_sub h₁ h₂,
    ← integral_sub h₂ h₃]
  congr 1
  · apply integral_congr_ae
    filter_upwards with t
    dsimp only [Z,M,rankPhase,rankFactor,gaussFactor,rankQuad,rankDiff]
    rw [max_eq_right (sharedKernel_nonneg _ _),mul_sub]
  · apply integral_congr_ae
    filter_upwards with t
    exact (mul_sub (Z t) (M t) (V t)).symm

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
