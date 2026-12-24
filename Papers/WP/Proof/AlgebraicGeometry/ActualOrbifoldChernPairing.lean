import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenIntegration
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientChernClass
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasRefinementStokes

/-! Construct the intersection algebra using quotient-chart integration, the
marked line connections and an explicit primitive of the curvature difference. -/

noncomputable section
set_option autoImplicit false

open Filter WP.Geometry.Cohomology
open scoped BigOperators ContDiff Topology

namespace WP.AlgebraicGeometry

variable {ι A : Type} [Fintype ι]

/-- The weighted chart integral annihilates exact forms in all dimensions,
including dimension zero, using only the oriented sheets and scalar cutoffs. -/
theorem actualOrbifoldIntegral_exact {d : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint d)} (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    [∀ i j, Fintype (K i j)] [∀ i j, Nonempty (K i j)]
    (W : ι → ι → Set (RealChartPoint d)) (hW : ∀ i j, IsOpen (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint d → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (C.chart i))
    (hArrow : ∀ i j (s : (L i j).Sheet) (t : (R i j).Sheet), ∃ a : A,
      C.source a = i ∧ C.target a = j ∧
      (∀ x ∈ W i j, (L i j).map s x ∈ C.overlap a) ∧
      (∀ x ∈ W i j, C.arrow a ((L i j).map s x) = (R i j).map t x) ∧
      (∀ y ∈ C.overlap a, P.weight i y = ρ j i (C.arrow a y)) ∧
      (∀ y ∈ C.overlap a, ρ i j y = P.weight j (C.arrow a y)))
    (hLeftSupport : ∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) → ρ i j x = 0)
    (hRightSupport : ∀ i j x, x ∈ C.chart j \ (⋃ t, (R i j).map t '' W i j) →
      ρ j i =ᶠ[𝓝 x] 0) :
    C.exactForms d ≤ LinearMap.ker ((P.topIntegral G).comp (C.closedForms d).subtype) := by
  cases d with
  | zero => exact C.exactForms_le_ker_integral_zero (P.topIntegral G)
  | succ d =>
    apply C.exactForms_le_ker_integral_succ
    exact P.topIntegral_differential_of_oriented_refinement G K W hW L R ρ
      hOne hSmooth hArrow hLeftSupport hRightSupport

omit [Fintype ι] in
/-- A primitive for the difference proves the required equality of the actual
degree-two classes. The curvature uses the given logarithmic line connection. -/
theorem actualCurvatureComparison {d : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint d)}
    {B : OpenComplexLineFrames C} (D : OpenComplexLineConnection C B)
    (w : C.closedForms 2) (η : C.forms 1)
    (h : C.differential 1 η = w.val - (2 * Real.pi ^ 2) • D.curvature) :
    (C.exactForms 2).mkQ w = (2 * Real.pi ^ 2) • D.firstChernQuotient := by
  let κ : C.closedForms 2 := ⟨D.curvature, D.differential_curvature⟩
  change (C.exactForms 2).mkQ w = (2 * Real.pi ^ 2) • (C.exactForms 2).mkQ κ
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ, C.exactForms_succ]
  exact ⟨η, Subtype.ext h⟩

/-- On a finite oriented quotient presentation of the specified dimension,
the algebra, unit, top integral and cotangent classes come from one and the
same chart complex. The form identity is checked before passing to classes. -/
def actualOrbifoldChernPairing {g n : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint (2 * WP.dimension g n))}
    (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    [∀ i j, Fintype (K i j)] [∀ i j, Nonempty (K i j)]
    (W : ι → ι → Set (RealChartPoint (2 * WP.dimension g n))) (hW : ∀ i j, IsOpen (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint (2 * WP.dimension g n) → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (C.chart i))
    (hArrow : ∀ i j (s : (L i j).Sheet) (t : (R i j).Sheet), ∃ a : A,
      C.source a = i ∧ C.target a = j ∧
      (∀ x ∈ W i j, (L i j).map s x ∈ C.overlap a) ∧
      (∀ x ∈ W i j, C.arrow a ((L i j).map s x) = (R i j).map t x) ∧
      (∀ y ∈ C.overlap a, P.weight i y = ρ j i (C.arrow a y)) ∧
      (∀ y ∈ C.overlap a, ρ i j y = P.weight j (C.arrow a y)))
    (hLeftSupport : ∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) → ρ i j x = 0)
    (hRightSupport : ∀ i j x, x ∈ C.chart j \ (⋃ t, (R i j).map t '' W i j) →
      ρ j i =ᶠ[𝓝 x] 0)
    {B : OpenComplexLineFrames C} (D : OpenComplexLineConnection C B)
    {M : Fin n → OpenComplexLineFrames C} (conn : ∀ i, OpenComplexLineConnection C (M i))
    (w : C.closedForms 2) (η : C.forms 1)
    (h : C.differential 1 η = w.val - (2 * Real.pi ^ 2) • D.curvature) :
    WP.External.DMClasses.{0} g n :=
  C.actualDMClasses
    (P.cohomologyTopIntegral G (actualOrbifoldIntegral_exact P G K W hW L R ρ
      hOne hSmooth hArrow hLeftSupport hRightSupport))
    D.firstChernQuotient ((C.exactForms 2).mkQ w) (fun i => (conn i).firstChernQuotient)
    (actualCurvatureComparison D w η h)

end WP.AlgebraicGeometry
