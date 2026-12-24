import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreVariance

/-! Measured base subtraction on the same pair of atlases as the cubic integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry WP.Geometry.Cohomology MeasureTheory
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open ComplexEtale Pieces Forget Forget.Descent Drop Collision Collision.FibrePatch

attribute [local instance] finiteType
attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra


section Forms

variable {g n e : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y e} (R : P.Pairs)

set_option synthInstance.maxHeartbeats 170000 in
-- Identify all direct sum instances on the graded ring.
set_option maxHeartbeats 1500000 in
-- Compare products of forms with products on the graded quotient.
private theorem square_inclusion (a : (realDiagram R).closedForms 2) :
    let b := (realDiagram R).closedWedge 2 2 a a
    incForm R 1 a ^ 2 = incForm R 2 b ∧
    incForm R 1 a ^ 4 = incForm R 4 ((realDiagram R).closedWedge 4 4 b b) := by
  intro b
  let C := realDiagram R
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  have he : incForm R 1 a ^ 2 = incForm R 2 b := by
    rw [pow_two]
    unfold incForm
    rw [DirectSum.of_mul_of]
    rfl
  refine ⟨he,?_⟩
  rw [pow_add (incForm R 1 a) 2 2,he]
  unfold incForm
  rw [DirectSum.of_mul_of]
  rfl

end Forms

set_option synthInstance.maxHeartbeats 170000 in
-- Resolve the additive structure on the closed-form quotients before evaluation.
set_option maxHeartbeats 1200000 in
-- The pairing compares a monomial and its representative in the graded direct sum.
private theorem base_pair_eq {ι : Type} {Y : ι → Family 3 0}
    [∀ i, LocallyOfFiniteType (Y i).ground]
    {P : Pieces Y (WP.dimension 3 0)} (R : P.Pairs) {N : ℕ} (U : P.FiniteCover N)
    {A : P.DetFrames} (t : AtlasUnion.LogConnection R A) (a : AtlasUnion.Connections R)
    (l : ℕ) :
    AtlasUnion.pairing R U t a (AtlasUnion.monomial l 0) =
      (realDiagram R).integrateEven (WP.dimension 3 0) (U.pair R) (t.inEvenRing ^ l) := by
  unfold AtlasUnion.pairing AtlasUnion.value AtlasUnion.evaluate AtlasUnion.monomial
  let C := realDiagram R
  let _ : ∀ i, AddCommGroup (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommGroup (C.closedFormQuotient (2 * i)))
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  unfold OpenComplexLineConnection.inEvenRing
  rfl


private theorem hr : 2 < 2 * 3 + 0 := by decide
local notation "R" => comparisons (g := 3) (n := 0) hr
local notation "S" => arrows (g := 3) (n := 0) hr
local notation "k" => logarithmicConnection (g := 3) (n := 0) hr
local notation "U" => baseCover (g := 3) (n := 0) hr
local notation "V" => cover (g := 3) (n := 0) hr
local notation "D₀" => dimension_succ (g := 3) (n := 0) hr
local notation "D" => Drop.division (g := 3) (n := 0) hr

variable (B : FormTwo hr) (μ : SourceMetric hr)
local notation "b₂" => OpenSmoothChartArrows.closedWedge (realDiagram R) 2 2 B B
local notation "b₄" => OpenSmoothChartArrows.closedWedge (realDiagram R) 4 4 b₂ b₂

def baseMoment : ℝ :=
  ∑ j, ∫ x, Collision.coefficient R U (p := 4 + 8) (by decide)
    ((realDiagram R).wedge (b₂).val (b₄).val) j x

def testedMoment : ℝ :=
  ∑ j, ∫ x, ∑ i, ∫ y, localDensity D₀ V D (p := 6) (q := 8) (by decide)
    (curvatureCube S (Pieces.chern S 0 μ)).val i j (x,y)
    ((b₄).val.val ((U).normalized R j).target x) ∂parameterMeasure

private theorem logarithmic_test (hB : cuspClass hr B = logarithmic hr) :
    incForm R 1 B = (k).inEvenRing :=
  congrArg (DirectSum.of (realDiagram R).evenClass 1) hB

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 220000 in
-- Resolve the additive groups on the direct sum of the chart quotients.
set_option maxHeartbeats 2100000 in
-- Compare the two presentations of the top pairing of the logarithmic class.
theorem base_moment (hB : cuspClass hr B = logarithmic hr) :
    baseMoment B = 176557 / 107520 := by
  have he := first_moments.1
  rw [actualPull_dilaton] at he
  have hh : actualMixed hr 6 0 = 176557 / 107520 := by
    norm_num at he
    linarith
  rw [← hh,actualMixed_atlas hr R (atlas hr) U k (connections hr),
    base_pair_eq]
  unfold baseMoment
  rw [← product_integral R U (p:=2) (q:=4) (by decide) b₂ b₄,
    ← (square_inclusion R B).1,← (square_inclusion R B).2,
    ← pow_add,logarithmic_test B hB,show (2 + 4 : ℕ) = 6 from rfl]

set_option maxHeartbeats 1500000 in
-- The same fourth power of the chosen base form occurs in both top integrals.
theorem tested_moment (hB : cuspClass hr B = logarithmic hr) :
    testedMoment B μ = metricMoment μ k := by
  let J := Drop.aligned hr
  have ho := Drop.oriented hr
  unfold testedMoment metricMoment
  rw [← J.projected ho (p:=3) (q:=4) (by decide)
        (curvatureCube S (Pieces.chern S 0 μ)) b₄,
      ← J.projected ho (p:=3) (q:=4) (by decide)
        (curvatureCube S (Pieces.chern S 0 μ)) (curvatureFourth R k),
      ← (square_inclusion R B).2,← fourth_form R k,logarithmic_test B hB]

theorem corrected_moment (hB : cuspClass hr B = logarithmic hr) :
    testedMoment B μ - 3 / 16 * baseMoment B =
      -374629 / 5160960 + 57480192 * Cubic.toddDegree := by
  rw [tested_moment B μ hB,base_moment B hB,metric_todd]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
