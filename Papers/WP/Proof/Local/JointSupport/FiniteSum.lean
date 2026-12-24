import Papers.WP.Proof.Local.JointSupport.Fibre

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.JointSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.WordLines WP.V5.Local.WordMinimum WP.V5.Local.TupleAnnular

/-- The new integral is exactly the EXISTING ordered distinct finite-window
tuple sum. No arbitrary tuple injectivity premise or replacement count
measure is introduced. The arbitrary test need not be measurable for this
pointwise finite identity. -/
theorem supportTupleValue_eq_finite_sum (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (p : FrameParameter) :
    supportTupleValue R j test p =
      ∑ t : OrderedTuple (framedConfiguration p.1.val R (modelFrame p.2)).atoms j,
        (supportTupleSet j).indicator test (p,fun i => (t.val i).val) := by
  change (∫⁻ t, (supportTupleSet j).indicator test (p,t)
    ∂orderedFactorialMeasure (framedConfiguration p.1.val R (modelFrame p.2)) j) = _
  rw [orderedFactorialMeasure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]

/-- Exact original area-angle frame coordinates, UNNORMALIZED even at
infinite coarea. This equality does not assert quotient descent of arbitrary
coordinate tests. -/
theorem supportCoordinateFibre_eq_frameCoordinates (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (Gamma : CoreGroup) :
    supportCoordinateFibre R j test Gamma =
      ∫⁻ p : ℍ × ℝ, supportTupleValue R j test (Gamma,p) ∂frameCoordinateMeasure Gamma.val := by
  let := rotationAngleLaw_isProbability
  unfold supportCoordinateFibre frameCoordinateMeasure
  rw [Measure.restrict_prod_eq_prod_univ]
  rw [←lintegral_indicator ((measurable_dirichletDomain Gamma.val).prod MeasurableSet.univ)]
  congr 1
  funext p
  simp only [coordinateDirichletSet,Set.indicator,mem_ofPred_eq,mem_prod,mem_univ,and_true]
  rfl

/-- The physical nonannular support at order zero is empty. This is not the
separate factorial-zero vacuum mass, which remains one. -/
theorem supportTupleSet_zero : supportTupleSet 0=∅ := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,_hFull⟩ := hp.2
    have he : shortBasedWords (backTuple (modelFrame p.1.2) p.2)=∅ := by
      simp [shortBasedWords,basedLetters]
    rw [he,wordGraph_empty] at hx
    exact hx
  · intro hp
    exact hp.elim

theorem supportTupleValue_zero (R : ℝ)
    (test : FrameParameter × (Fin 0 → PSL2) → ℝ≥0∞) (p : FrameParameter) :
    supportTupleValue R 0 test p=0 := by
  simp only [supportTupleValue,supportTupleSet_zero,Set.indicator_empty,lintegral_zero]

theorem supportCoordinateFibre_zero (R : ℝ)
    (test : FrameParameter × (Fin 0 → PSL2) → ℝ≥0∞) (Gamma : CoreGroup) :
    supportCoordinateFibre R 0 test Gamma=0 := by
  unfold supportCoordinateFibre
  have hi (p : ℍ × ℝ) : coordinateDirichletSet.indicator (supportTupleValue R 0 test) (Gamma,p)=0 := by
    by_cases hp : (Gamma,p) ∈ coordinateDirichletSet
    · rw [Set.indicator_of_mem hp,supportTupleValue_zero]
    · exact Set.indicator_of_notMem hp _
  simp_rw [hi]
  exact lintegral_zero

end WP.V5.Local.JointSupport
