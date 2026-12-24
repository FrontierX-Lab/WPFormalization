import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedRemainderRemovable
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorEndpoint
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveSegmentEndpoint
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleEndpoint

/-! The only remaining finite-junction estimates are the literal matching-circle endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Metric Set PainleveKapaevActual
open scoped Topology

private theorem tendsto_mul_sub_of_analyticAt {p : ℂ} {A : ℂ → ℂ} (hA : AnalyticAt ℂ A p)
    (U : Set ℂ) : Tendsto (fun z : ℂ => (z - p) * A z) (𝓝[U] p) (𝓝 0) := by
  have hId : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p) := tendsto_id
  simpa only [sub_self, zero_mul] using
    ((hId.sub_const p).mul hA.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := U))

private theorem mem_actualDividedCircleSupport_of_norm_shift {a ρ : ℝ} {p : ℂ}
    (hp : ‖p + 2 * (a : ℂ)‖ = a * ρ) : p ∈ sphere (-2 * (a : ℂ)) (a * ρ) := by
  rw [mem_sphere, dist_eq_norm, show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring, hp]

/-- Once the four circle endpoints are controlled, the four other original terms
already have the growth bounds that give an entire reconstructed remainder. -/
theorem exists_entire_actualDividedCauchyRemainder_of_circle_junctions {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2)
    (hCircle : ∀ p ∈ actualDividedJunctions a ρ, p ∈ sphere (-2 * (a : ℂ)) (a * ρ) →
      Tendsto (fun z : ℂ => (z - p) * actualDividedCircleCauchy a ρ x i j z)
        (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (fun z => actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedCauchySum a ρ x i j z) (actualDividedOffSupport a ρ) := by
  apply exists_entire_actualDividedCauchyRemainder h hx hZero i j
  intro p hp k
  let U := actualDividedOffSupport a ρ
  have hExt (upper : Bool) :
      Tendsto (fun z : ℂ => (z - p) * actualDividedExteriorCauchy a ρ x upper i j z)
        (𝓝[U] p) (𝓝 0) := by
    by_cases hE : p ∈ actualDividedExteriorSupport a ρ upper
    · rcases actualDividedJunction_norm_shift_cases h hp with he | he
      · have hIm := actualDividedExteriorSupport_im_sign h hE
        rw [he, ofReal_im, mul_zero] at hIm
        exact (lt_irrefl _ hIm).elim
      · rw [actualDividedExterior_circle_inter_eq_endpoint h hE
          (mem_actualDividedCircleSupport_of_norm_shift he)]
        exact tendsto_mul_actualDividedExteriorCauchy_at_endpoint h hx hZero upper i j
    · exact tendsto_mul_sub_of_analyticAt (actualDividedExteriorCauchy_analyticOff
        h hx hZero upper i j p hE) U
  fin_cases k
  · change Tendsto (fun z : ℂ => (z - p) * actualDividedSaddleCauchy a x i j z) (𝓝[U] p) (𝓝 0)
    by_cases hS : p ∈ range (saddleContour a)
    · rcases actualDividedJunction_norm_shift_cases h hp with rfl | he
      · exact tendsto_mul_actualDividedSaddleCauchy_at_junction h hx hZero i j
      · exact (notMem_actualDividedCircleSupport_of_saddle h hS
          (mem_actualDividedCircleSupport_of_norm_shift he)).elim
    · exact tendsto_mul_sub_of_analyticAt
        (actualDividedSaddleCauchy_analyticOff h.positiveScale hx hZero i j p hS) U
  · change Tendsto (fun z : ℂ => (z - p) * actualDividedPositiveSegmentCauchy a ρ x i j z)
      (𝓝[U] p) (𝓝 0)
    by_cases hS : p ∈ actualDividedPositiveSegmentSupport a ρ
    · have hIncl : U ⊆ {z : ℂ | z.im ≠ 0} :=
        fun _ hz => actualDividedOffSupport_off_real hz
      rcases actualDividedJunction_norm_shift_cases h hp with rfl | he
      · exact (tendsto_mul_actualDividedPositiveSegmentCauchy_at_endpoint h hx
          (Or.inr (rfl : a = a)) i j).mono_left (nhdsWithin_mono _ hIncl)
      · rw [actualDividedPositive_circle_inter_eq_endpoint hS
          (mem_actualDividedCircleSupport_of_norm_shift he)]
        exact (tendsto_mul_actualDividedPositiveSegmentCauchy_at_endpoint h hx
          (Or.inl (rfl : a * ρ - 2 * a = a * ρ - 2 * a)) i j).mono_left
          (nhdsWithin_mono _ hIncl)
    · exact tendsto_mul_sub_of_analyticAt (actualDividedPositiveSegmentCauchy_analyticOff h hx
        i j p hS) U
  · by_cases hpC : p ∈ sphere (-2 * (a : ℂ)) (a * ρ)
    · exact hCircle p hp hpC
    · exact tendsto_mul_sub_of_analyticAt (actualDividedCircleCauchy_analyticOff h hx i j p hpC) U
  · exact hExt true
  · exact hExt false

end WP.Analysis.PainleveKapaevSaddleActual
