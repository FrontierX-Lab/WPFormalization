import Papers.WP.Proof.Analysis.Cohomology.ActualFiniteQuotientChartRefinement

/-! Finite partition exchange for actual normalized quotient-chart integrals. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set
open scoped BigOperators

namespace WP.Geometry.Cohomology

abbrev RealChartPoint (d : ℕ) := Fin d → ℝ

abbrev RealChartTopForm (d : ℕ) :=
  RealChartPoint d → RealChartPoint d [⋀^Fin d]→L[ℝ] ℝ

/-- Multiply a chart top form by a scalar cut-off before integration. -/
def realChartWeight {d : ℕ} (cutoff : RealChartPoint d → ℝ) (ω : RealChartTopForm d) :
    RealChartTopForm d := fun x => cutoff x • ω x

/-- Finite linearity for an actual cut-up top form on one quotient chart. The
normalization continues to use the order of the same group in every summand. -/
theorem finiteQuotientTopIntegral_partition {G J : Type} [Fintype G] [Fintype J]
    {d : ℕ} (U : Set (RealChartPoint d)) (hU : MeasurableSet U) (ω : RealChartTopForm d)
    (cutoff : J → RealChartPoint d → ℝ) (hOne : ∀ x ∈ U, ∑ j, cutoff j x = 1)
    (hInt : ∀ j, IntegrableOn
      (fun x => realChartWeight (cutoff j) ω x (Pi.basisFun ℝ (Fin d))) U) :
    finiteQuotientTopIntegral G U ω =
      ∑ j, finiteQuotientTopIntegral G U (realChartWeight (cutoff j) ω) := by
  unfold finiteQuotientTopIntegral realChartTopIntegral
  rw [← Finset.mul_sum]
  apply congrArg ((Fintype.card G : ℝ)⁻¹ * ·)
  rw [← integral_finsetSum Finset.univ (fun j _ => hInt j)]
  apply setIntegral_congr_fun hU
  intro x hx
  simp only [realChartWeight, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← Finset.sum_mul, hOne x hx, one_mul]

/-- The sheets of a lift from one overlap chart to a quotient chart. The
sheet count uses the orders of both original groups. -/
structure FiniteQuotientOverlapLift {d : ℕ} (G K : Type) [Fintype G] [Fintype K]
    (W U : Set (RealChartPoint d)) where
  Sheet : Type
  sheetFintype : Fintype Sheet
  map : Sheet → RealChartPoint d → RealChartPoint d
  differential : Sheet → RealChartPoint d → RealChartPoint d →L[ℝ] RealChartPoint d
  injectiveOn : ∀ p, InjOn (map p) W
  hasDerivative : ∀ p x, x ∈ W → HasFDerivWithinAt (map p) (differential p x) W x
  orientation : ∀ p x, x ∈ W → 0 ≤ (differential p x).det
  measurableImage : ∀ p, MeasurableSet (map p '' W)
  disjointImages : Pairwise (Disjoint on fun p => map p '' W)
  imageSubset : (⋃ p, map p '' W) ⊆ U
  order : Fintype.card G = @Fintype.card Sheet sheetFintype * Fintype.card K

/-- A weighted form supported over the sheets of an actual overlap has the
same normalized integral as its common pullback to the overlap chart. -/
theorem finiteQuotientTopIntegral_eq_on_overlapLift {G K : Type}
    [Fintype G] [Fintype K] [Nonempty G] [Nonempty K] {d : ℕ}
    {W U : Set (RealChartPoint d)} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (lift : FiniteQuotientOverlapLift G K W U) (ω θ : RealChartTopForm d)
    (hPull : ∀ p x, x ∈ W →
      (ω (lift.map p x)).compContinuousLinearMap (lift.differential p x) = θ x)
    (hZero : ∀ x ∈ U \ (⋃ p, lift.map p '' W), ω x (Pi.basisFun ℝ (Fin d)) = 0)
    (hInt : Integrable (fun x => ω x (Pi.basisFun ℝ (Fin d)))) :
    finiteQuotientTopIntegral G U ω = finiteQuotientTopIntegral K W θ := by
  let : Fintype lift.Sheet := lift.sheetFintype
  calc
    finiteQuotientTopIntegral G U ω =
        finiteQuotientTopIntegral G (⋃ p, lift.map p '' W) ω := by
      unfold finiteQuotientTopIntegral realChartTopIntegral
      exact congrArg ((Fintype.card G : ℝ)⁻¹ * ·)
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU lift.imageSubset hZero)
    _ = finiteQuotientTopIntegral K W θ :=
      finiteQuotientTopIntegral_refinement W hW lift.map lift.differential lift.injectiveOn
        lift.hasDerivative lift.orientation lift.measurableImage lift.disjointImages lift.order
        ω θ hPull hInt

section Exchange

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
variable (G : I → Type) (H : J → Type) (K : I → J → Type)
variable [∀ i, Fintype (G i)] [∀ j, Fintype (H j)] [∀ i j, Fintype (K i j)]
variable [∀ i, Nonempty (G i)] [∀ j, Nonempty (H j)] [∀ i j, Nonempty (K i j)]

/-- Exchange two finite partitions on actual top forms. Each doubly weighted
form pulls back to the same form on the common overlap, through the sheets
for that chart and with its original finite group order. -/
theorem finiteQuotientTopIntegral_partition_exchange
    (U : I → Set (RealChartPoint d)) (V : J → Set (RealChartPoint d))
    (W : I → J → Set (RealChartPoint d))
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ j, MeasurableSet (V j))
    (hW : ∀ i j, MeasurableSet (W i j))
    (leftLift : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (U i))
    (rightLift : ∀ i j, FiniteQuotientOverlapLift (H j) (K i j) (W i j) (V j))
    (α : I → RealChartTopForm d) (β : J → RealChartTopForm d)
    (ρ : I → RealChartPoint d → ℝ) (σ : J → RealChartPoint d → ℝ)
    (rightCut : I → J → RealChartPoint d → ℝ) (leftCut : J → I → RealChartPoint d → ℝ)
    (hRightOne : ∀ i x, x ∈ U i → ∑ j, rightCut i j x = 1)
    (hLeftOne : ∀ j x, x ∈ V j → ∑ i, leftCut j i x = 1)
    (θ : I → J → RealChartTopForm d)
    (hLeftPull : ∀ i j p x, x ∈ W i j →
      (realChartWeight (rightCut i j) (realChartWeight (ρ i) (α i))
        ((leftLift i j).map p x)).compContinuousLinearMap ((leftLift i j).differential p x) =
          θ i j x)
    (hRightPull : ∀ i j p x, x ∈ W i j →
      (realChartWeight (leftCut j i) (realChartWeight (σ j) (β j))
        ((rightLift i j).map p x)).compContinuousLinearMap ((rightLift i j).differential p x) =
          θ i j x)
    (hLeftZero : ∀ i j x, x ∈ U i \ (⋃ p, (leftLift i j).map p '' W i j) →
      realChartWeight (rightCut i j) (realChartWeight (ρ i) (α i)) x
        (Pi.basisFun ℝ (Fin d)) = 0)
    (hRightZero : ∀ i j x, x ∈ V j \ (⋃ p, (rightLift i j).map p '' W i j) →
      realChartWeight (leftCut j i) (realChartWeight (σ j) (β j)) x
        (Pi.basisFun ℝ (Fin d)) = 0)
    (hLeftInt : ∀ i j, Integrable (fun x =>
      realChartWeight (rightCut i j) (realChartWeight (ρ i) (α i)) x (Pi.basisFun ℝ (Fin d))))
    (hRightInt : ∀ i j, Integrable (fun x =>
      realChartWeight (leftCut j i) (realChartWeight (σ j) (β j)) x (Pi.basisFun ℝ (Fin d)))) :
    (∑ i, finiteQuotientTopIntegral (G i) (U i) (realChartWeight (ρ i) (α i))) =
      ∑ j, finiteQuotientTopIntegral (H j) (V j) (realChartWeight (σ j) (β j)) := by
  let leftPiece (i : I) (j : J) :=
    finiteQuotientTopIntegral (G i) (U i)
      (realChartWeight (rightCut i j) (realChartWeight (ρ i) (α i)))
  let rightPiece (i : I) (j : J) :=
    finiteQuotientTopIntegral (H j) (V j)
      (realChartWeight (leftCut j i) (realChartWeight (σ j) (β j)))
  have hPair (i : I) (j : J) : leftPiece i j = rightPiece i j := by
    exact (finiteQuotientTopIntegral_eq_on_overlapLift (hU i) (hW i j) (leftLift i j) _ (θ i j)
      (hLeftPull i j) (hLeftZero i j) (hLeftInt i j)).trans
      (finiteQuotientTopIntegral_eq_on_overlapLift (hV j) (hW i j) (rightLift i j) _ (θ i j)
        (hRightPull i j) (hRightZero i j) (hRightInt i j)).symm
  calc
    (∑ i, finiteQuotientTopIntegral (G i) (U i) (realChartWeight (ρ i) (α i))) =
        ∑ i, ∑ j, leftPiece i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact finiteQuotientTopIntegral_partition (U i) (hU i) _ (rightCut i)
        (hRightOne i) (fun j => (hLeftInt i j).integrableOn)
    _ = ∑ j, ∑ i, leftPiece i j := Finset.sum_comm
    _ = ∑ j, ∑ i, rightPiece i j := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hPair i j
    _ = ∑ j, finiteQuotientTopIntegral (H j) (V j) (realChartWeight (σ j) (β j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (finiteQuotientTopIntegral_partition (V j) (hV j) _ (leftCut j)
        (hLeftOne j) (fun i => (hRightInt i j).integrableOn)).symm

end Exchange

end WP.Geometry.Cohomology
