import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveAngularCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The positive one-boundary BMZ cells in actual finite angular and
simplex coordinates. Higher-degree branches have the same angular
measure and two independent boundary simplex labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.CuspOpening
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry

/-- The original BMZ boundary simplex of size L/2, in its first k free
coordinates. The omitted coordinate is L/2 minus their sum. -/
def openingSimplexFree (k : ℕ) (L : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < L/2}

def openingLastCoordinate {k : ℕ} (L : ℝ) (x : Fin k → ℝ) : ℝ :=
  L/2-∑ i, x i

/-- The zero-dimensional factor has mass one, even at the cusp L=0. -/
def openingSimplexMeasure (k : ℕ) (L : ℝ) : Measure (Fin k → ℝ) :=
  if k = 0 then volume else volume.restrict (openingSimplexFree k L)

theorem opening_simplex_free_measurable (k : ℕ) (L : ℝ) :
    MeasurableSet (openingSimplexFree k L) := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := by
    have hEq : {x : Fin k → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin k, {x | 0 < x i} := by ext; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi
  exact h1.inter (measurableSet_lt (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)

/-- Exact physical labels of a boundary vertex of degree one. -/
theorem opening_degree_one_labels (L : ℝ) (x : Fin 0 → ℝ) :
    openingLastCoordinate L x = L/2 := by
  simp [openingLastCoordinate]

private theorem opening_simplex_measure_zero (L : ℝ) :
    openingSimplexMeasure 0 L = Measure.dirac (0 : Fin 0 → ℝ) := by
  unfold openingSimplexMeasure
  rw [ite_eq_left rfl]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) = _
  exact Measure.pi_of_empty _ _

abbrev OpeningLeafCode (N : ℕ) := (FiniteTree × Equiv.Perm (Fin N)) × ((Fin 0 → ℝ) × (Fin 0 → ℝ))

/-- A vertex of degree k+2 is cut cyclically at its branch containing
the smallest label; each remaining branch is a genuine planted binary
tree of the other cusp labels. The two k+1 free lists record w and v. -/
abbrev HigherOpeningCoordinates (N k : ℕ) (s : Fin (k+2) → Shape) :=
  ((i : Fin (k+2)) → Coordinates (s i)) ×
    (((Fin (k+1) → ℝ) × (Fin (k+1) → ℝ)) × Equiv.Perm (Fin N))

abbrev HigherOpeningCode (N : ℕ) :=
  Σ k : ℕ, Σ s : Fin (k+2) → Shape, HigherOpeningCoordinates N k s

abbrev PositiveOpeningCode (N : ℕ) := OpeningLeafCode N ⊕ HigherOpeningCode N

/-- Cutting the cyclic order at the unique branch containing label 0
keeps one representative of every actual rooted target boundary. -/
def anchoredCuspPermutations (N k : ℕ) (s : Fin (k+2) → Shape) : Set (Equiv.Perm (Fin N)) :=
  {p | ∃ j : Fin N, j.val < (s 0).numLeaves ∧ (p j).val = 0}

/-- Product measure on a genuine higher-degree BMZ cell, after cyclic
rooting by the least labeled cusp. There is no boundary-size dependence
in the angular factor. -/
def higherOpeningCell (N k : ℕ) (s : Fin (k+2) → Shape) (L : ℝ) :
    Measure (HigherOpeningCoordinates N k s) :=
  (Measure.pi (fun i => cellMeasure 0 (s i))).prod
    (((openingSimplexMeasure (k+1) L).prod (openingSimplexMeasure (k+1) L)).prod
      (Measure.count.restrict (anchoredCuspPermutations N k s)))

def higherOpeningMeasure (N : ℕ) (L : ℝ) : Measure (HigherOpeningCode N) := by
  classical
  exact Measure.sum fun k : ℕ =>
    Measure.sum fun s : Fin (k+2) → Shape =>
      if (∑ i, (s i).numLeaves) = N then
        Measure.map (fun x => ⟨k, ⟨s,x⟩⟩) (higherOpeningCell N k s L)
      else 0

/-- Degree-one part of the positive BMZ measure, retaining both
zero-dimensional factors of the actual positive boundary. -/
def openingLeafMeasure (N : ℕ) (L : ℝ) : Measure (OpeningLeafCode N) :=
  (labelledCellSum N).prod ((openingSimplexMeasure 0 L).prod (openingSimplexMeasure 0 L))

/-- The full positive one-boundary code measure, with the exact same
factor 2^(N−1) as in the labeled cusped WP chart. -/
def positiveOpeningMeasure (N : ℕ) (L : ℝ) : Measure (PositiveOpeningCode N) :=
  labelledChartConstant N •
    (Measure.map Sum.inl (openingLeafMeasure N L) + Measure.map Sum.inr (higherOpeningMeasure N L))

/-- The actual degree-one insertion; its physical final labels are
both L/2 by opening_degree_one_labels. -/
def openingCodeInsertion (N : ℕ) (x : FiniteTree × Equiv.Perm (Fin N)) : PositiveOpeningCode N :=
  Sum.inl (x,(0,0))

theorem opening_code_insertion_measurable (N : ℕ) : Measurable (openingCodeInsertion N) :=
  measurable_inl.comp (measurable_id.prodMk measurable_const)

/-- Zero-dimensional factors prove identity of the raw degree-one
contribution with the actual old labeled angle measure. -/
theorem opening_leaf_measure_eq_insert (N : ℕ) (L : ℝ) :
    Measure.map Sum.inl (openingLeafMeasure N L) =
      Measure.map (openingCodeInsertion N) (labelledCellSum N) := by
  let : IsFiniteMeasure (finiteCellSum N) := ⟨by
    rw [finiteCellSum_mass,←Common.legacy_treeCoefficient]
    exact WP.V5.BC.treeCoefficient_lt_top 0 N⟩
  let : IsFiniteMeasure (labelledCellSum N) := ⟨by
    unfold labelledCellSum
    rw [←univ_prod_univ,Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  let i (x : FiniteTree × Equiv.Perm (Fin N)) : OpeningLeafCode N := (x,(0,0))
  have hι : Measurable i := measurable_id.prodMk measurable_const
  rw [openingLeafMeasure,opening_simplex_measure_zero,Measure.dirac_prod_dirac,Measure.prod_dirac]
  change Measure.map Sum.inl (Measure.map i _) = _
  rw [Measure.map_map measurable_inl hι]
  rfl

end WP.V5.CuspOpening
