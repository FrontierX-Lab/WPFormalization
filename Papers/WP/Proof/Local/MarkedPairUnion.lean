import Papers.WP.Proof.Local.MarkedPairRank

/-! Remove the marked word conditioning without a union loss. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


theorem sum_over_words {μ : Measure FiniteTree} [IsProbabilityMeasure μ]
    (S : Set FiniteTree) (E : Set Word) (hS : S ⊆ ordinaryMarkedWordReadout ⁻¹' E)
    (c : ℝ≥0∞)
    (h : ∀ w ∈ E, μ (S ∩ {t | ordinaryMarkedWordReadout t = w}) ≤
      μ {t | ordinaryMarkedWordReadout t = w} * c) : μ S ≤ c := by
  let A (w : Word) := {t | ordinaryMarkedWordReadout t = w}
  have hm (w : Word) : MeasurableSet (A w) :=
    measurable_ordinaryMarkedWordReadout (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro w v hne
    exact Set.disjoint_left.mpr fun _ hw hv => hne (Eq.trans (Eq.symm hw) hv)
  have hu : ⋃ w, A w = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨_,rfl⟩
  have hs : S ⊆ ⋃ w, S ∩ A w := fun _ ht => Set.mem_iUnion.mpr ⟨_,ht,rfl⟩
  have hw (w : Word) : μ (S ∩ A w) ≤ μ (A w) * c := by
    by_cases he : w ∈ E
    · exact h w he
    have hz : S ∩ A w = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      he ((show ordinaryMarkedWordReadout t = w from ht.2) ▸
        (show ordinaryMarkedWordReadout t ∈ E from hS ht.1))
    simp [hz]
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hw).trans ?_))
  rw [ENNReal.tsum_mul_right,← measure_iUnion hd hm,hu,measure_univ,one_mul]

theorem pair_tail_leaf {N D : ℕ} (hn : 0 < N)
    {a b R L : ℝ} (hR : 1 ≤ R) (ha : a ≤ L * R ^ 2) (hb : b ≤ L * R ^ 2)
    {x : ℝ} (hx : 0 < x) (i j : Word → ℕ) {G : Set FiniteTree}
    (hG : G ⊆ ordinaryMarkedWordReadout ⁻¹' pairGood D a b (L * R ^ 2) i j) :
    ChildLaw.conditionedChild N (G ∩ {t | x ≤ |R⁻¹ * rankGap i j t|}) ≤
      2 * armRate L (x/2) := by
  have := ChildLaw.conditionedChild_probability N hn
  apply sum_over_words _ _ (Set.inter_subset_left.trans hG)
  intro w hw
  exact (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_right)).trans
    (pair_tail_word hn hR ha hb hx i j hw)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
