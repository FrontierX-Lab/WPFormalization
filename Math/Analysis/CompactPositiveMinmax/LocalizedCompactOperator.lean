module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

public section

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped NNReal

namespace WP.Analysis.CompactMinmax

/-- Uniformly precompact local masses give precompact mass when their finite
collection controls the original distance. -/
theorem totallyBounded_of_finite_local_masses {U H ι : Type*} [MetricSpace H]
    [Fintype ι] {E : ι → Type*} [∀ i, MetricSpace (E i)] [∀ i, CompleteSpace (E i)]
    (mass : U → H) (chart : ∀ i, U → E i) (weight : ι → ℝ≥0)
    (hChart : ∀ i, TotallyBounded (range (chart i)))
    (hMass : ∀ x y, dist (mass x) (mass y) ≤ ∑ i, (weight i : ℝ) * dist (chart i x) (chart i y)) :
    TotallyBounded (range mass) := by
  classical
  let g (x : U) (i : ι) := chart i x
  have hProd : IsCompact {v : ∀ i, E i | ∀ i, v i ∈ closure (range (chart i))} :=
    isCompact_pi_infinite fun i => (hChart i).closure.isCompact_of_isClosed isClosed_closure
  have hg : TotallyBounded (range g) := hProd.totallyBounded.subset <| by
    rintro _ ⟨u, rfl⟩ i
    exact subset_closure ⟨u, rfl⟩
  let representative (v : range g) : U := Classical.choose v.property
  have hRep (v : range g) : g (representative v) = v.val := Classical.choose_spec v.property
  let f (v : range g) : H := mass (representative v)
  have hf : LipschitzWith (∑ i, weight i) f := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    refine (hMass _ _).trans ?_
    simp only [NNReal.coe_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (weight i).coe_nonneg
    change dist (g (representative v) i) (g (representative w) i) ≤ dist v.val w.val
    rw [hRep v, hRep w]
    exact dist_le_pi_dist _ _ i
  have hU : TotallyBounded (univ : Set (range g)) := by
    have hPreimage : Subtype.val ⁻¹' range g = (univ : Set (range g)) :=
      Set.eq_univ_of_forall fun v => v.property
    rw [← hPreimage]
    exact totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing hg
  refine (hU.image hf.uniformContinuous).subset ?_
  rintro y ⟨x, rfl⟩
  let v : range g := ⟨g x, ⟨x, rfl⟩⟩
  refine ⟨v, mem_univ _, ?_⟩
  apply dist_le_zero.mp
  refine (hMass _ _).trans_eq ?_
  apply Finset.sum_eq_zero
  intro i _
  have hi : chart i (representative v) = chart i x := congrFun (hRep v) i
  rw [hi, dist_self, mul_zero]

/-- A dense collection of smooth vectors suffices to test compactness on a
fixed ball of any larger radius than the unit ball. -/
theorem compactOperator_of_dense_ball_mass {D V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (lift : D → V) (hDense : DenseRange lift) {r : ℝ} (hr : 1 < r)
    (hMass : TotallyBounded (j '' (ball 0 r ∩ range lift))) : IsCompactOperator j := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall j.toLinearMap zero_lt_one).2
  have hSub : j '' closedBall 0 1 ⊆ closure (j '' (ball 0 r ∩ range lift)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hNear : v ∈ closure (ball (0 : V) r ∩ range lift) :=
      isOpen_ball.inter_closure ⟨(closedBall_subset_ball hr) hv, hDense v⟩
    exact mem_closure_image j.continuous.continuousAt hNear
  exact (hMass.closure.isCompact_of_isClosed isClosed_closure).of_isClosed_subset isClosed_closure (closure_minimal hSub isClosed_closure)

end WP.Analysis.CompactMinmax
