import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedIntegralExchange
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasPartitionIntegrability
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenIntegration
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCutoffOverlap

/-! Local top density operators and partitions on a diagram of open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open MeasureTheory Function ContinuousAlternatingMap

variable {I A : Type} {m n N M : ℕ}

/-- A local operator on scalar test functions with values in oriented top forms. -/
structure IntegralOperator (C : OpenSmoothChartArrows I A (RealChartPoint m)) where
  val : I → (RealChartPoint m → ℝ) → RealChartPoint m → ℝ
  sum : ∀ {J : Type} [Fintype J] i x, x ∈ C.chart i →
    ∀ (χ : J → RealChartPoint m → ℝ) (η : RealChartPoint m → ℝ),
    (∀ j, DifferentiableAt ℝ (χ j) x) → η =ᶠ[𝓝 x] (fun z => ∑ j, χ j z) →
      val i η x = ∑ j, val i (χ j) x
  shift : ∀ a x, x ∈ C.overlap a → ∀ ψ : RealChartPoint m → ℝ,
    DifferentiableAt ℝ ψ (C.arrow a x) →
    val (C.source a) (ψ ∘ C.arrow a) x =
      (fderiv ℝ (C.arrow a) x).det * val (C.target a) ψ (C.arrow a x)
  compact : ∀ i χ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ C.chart i →
    Integrable (val i χ) ∧ support (val i χ) ⊆ tsupport χ

/-- Each chart cutoff has a smooth trace on every chart. -/
structure TracePartition (C : OpenSmoothChartArrows I A (RealChartPoint m)) (N : ℕ) where
  chart : Fin N → I
  weight : Fin N → RealChartPoint m → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (weight j)
  compact : ∀ j, HasCompactSupport (weight j)
  inside : ∀ j, tsupport (weight j) ⊆ C.chart (chart j)
  mass : Fin N → I → RealChartPoint m → ℝ
  smoothMass : ∀ j i, ContDiffOn ℝ ∞ (mass j i) (C.chart i)
  one : ∀ i x, x ∈ C.chart i → ∑ j, mass j i x = 1

namespace TracePartition

variable {C : OpenSmoothChartArrows I A (RealChartPoint m)}
variable (U : TracePartition C N) (V : TracePartition C M)

/-- The two orders of integration over the arrow space agree. -/
def Exchange : Prop :=
  ∀ (Ω : IntegralOperator C) k l,
    Integrable (fun z => U.weight k z * Ω.val (U.chart k) (V.mass l (U.chart k)) z) ∧
    Integrable (fun w => U.mass k (V.chart l) w * Ω.val (V.chart l) (V.weight l) w) ∧
    (∫ z, U.weight k z * Ω.val (U.chart k) (V.mass l (U.chart k)) z) =
      ∫ w, U.mass k (V.chart l) w * Ω.val (V.chart l) (V.weight l) w

theorem exchange_sum (h : U.Exchange V) (Ω : IntegralOperator C) :
    (∑ l, ∫ z, Ω.val (V.chart l) (V.weight l) z) =
      ∑ k, ∫ z, U.weight k z * Ω.val (U.chart k) (fun _ => 1) z := by
  calc
    _ = ∑ l, ∑ k, ∫ w, U.mass k (V.chart l) w * Ω.val (V.chart l) (V.weight l) w := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_finsetSum _ (fun k _ => (h Ω k l).2.1)]
      apply integral_congr_ae
      filter_upwards with w
      rw [← Finset.sum_mul]
      by_cases hw : w ∈ C.chart (V.chart l)
      · rw [U.one _ _ hw, one_mul]
      have hz : Ω.val (V.chart l) (V.weight l) w = 0 := by
        by_contra hn
        exact hw (V.inside l ((Ω.compact _ _ (V.smooth l) (V.compact l) (V.inside l)).2 hn))
      rw [hz, mul_zero]
    _ = ∑ k, ∑ l, ∫ z, U.weight k z * Ω.val (U.chart k) (V.mass l (U.chart k)) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => (h Ω k l).2.2.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_finsetSum _ (fun l _ => (h Ω k l).1)]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Finset.mul_sum]
      by_cases hz : z ∈ C.chart (U.chart k)
      · congr 1
        symm
        refine Ω.sum _ _ hz (fun l => V.mass l (U.chart k)) _ (fun l => ?_) ?_
        · exact ((V.smoothMass l _).contDiffAt
            ((C.chartOpen _).mem_nhds hz)).differentiableAt (by simp)
        filter_upwards [(C.chartOpen _).mem_nhds hz] with w hw
        exact (V.one _ _ hw).symm
      have he : U.weight k z = 0 := by
        by_contra hn
        exact hz (U.inside k (subset_tsupport _ hn))
      rw [he, zero_mul, zero_mul]

end TracePartition

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
