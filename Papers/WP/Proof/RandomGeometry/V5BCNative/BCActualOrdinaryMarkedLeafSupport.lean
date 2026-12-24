import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafEnvelope
import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.SizeConditioning

/-! Exact measurable partition by length at the original physical leaf count. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot WP.V5.Brownian.BC.Geometry

private theorem originalOrdinaryMarkedWordLength_ae_pos :
    ∀ᵐ t ∂criticalTreeMeasure (Real.pi / 2), 0 < (ordinaryMarkedWordReadout t).length := by
  have h :
      ∀ᵐ w ∂(criticalTreeMeasure (Real.pi / 2)).map ordinaryMarkedWordReadout,
        ReadsProjectedOffspringWord Prod.fst 1 w 0 := originalOrdinaryMarkedWordLaw_ae_reads
  have hRead := (ae_map_iff measurable_ordinaryMarkedWordReadout.aemeasurable
    (Set.to_countable {w | ReadsProjectedOffspringWord Prod.fst 1 w 0}).measurableSet).mp h
  filter_upwards [hRead] with t ht
  have hNonempty : ordinaryMarkedWordReadout t ≠ [] := by
    intro hEmpty
    change ReadsProjectedOffspringWord Prod.fst 1 (ordinaryMarkedWordReadout t) 0 at ht
    rw [hEmpty] at ht
    change ReadsOffspringWord 1 [] 0 at ht
    cases ht
  exact List.length_pos_iff.mpr hNonempty

/-- At most one physical leaf is marked by each vertex of the original
marked offspring word. The joint angular mass therefore vanishes below
the true physical leaf count in traversal length. -/
theorem originalOrdinaryMarked_length_leaves_zero_of_lt {n leaves : ℕ} (hn : n < leaves) :
    criticalTreeMeasure (Real.pi / 2)
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} = 0 := by
  by_cases hz : n = 0
  · subst n
    apply measure_mono_null (t := {t : FiniteTree | (ordinaryMarkedWordReadout t).length = 0})
    · exact fun _ ht => ht.1
    · have hNZ : ∀ᵐ t ∂criticalTreeMeasure (Real.pi / 2),
          ¬(ordinaryMarkedWordReadout t).length = 0 := by
        filter_upwards [originalOrdinaryMarkedWordLength_ae_pos] with t ht
        exact ht.ne'
      simpa only [not_not] using ae_iff.mp hNZ
  · let : NeZero n := ⟨hz⟩
    let μ := actualBCMarkedOffspring
    let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
    let ν := Measure.pi fun _ : Fin n => μ
    have hMark (i : Fin n) : ∀ᵐ x ∂ν, (x i).2 ≤ 1 :=
      (measurePreserving_eval (μ := fun _ : Fin n => μ) i).quasiMeasurePreserving.ae
        actualBCMarkedOffspring_ae_red_le_one
    have hAll : ∀ᵐ x ∂ν, ∀ i : Fin n, (x i).2 ≤ 1 := ae_all_iff.mpr hMark
    have hNeg : ∀ᵐ x ∂ν, ¬(bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧
        ∑ i, (x i).2 = leaves) := by
      filter_upwards [hAll] with x hx
      rintro ⟨_, hLeaves⟩
      have hSum : (∑ i : Fin n, (x i).2) ≤ n := by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
        simpa using h
      rw [hLeaves] at hSum
      exact (not_le_of_gt hn) hSum
    have hEq := originalOrdinaryCriticalTree_length_leaf_mass_mul (n := n) leaves
    change (n : ℝ≥0∞) * criticalTreeMeasure (Real.pi / 2)
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} = _ at hEq
    have hNull : ν {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧
        ∑ i, (x i).2 = leaves} = 0 := by
      simpa only [not_not] using ae_iff.mp hNeg
    change _ = ν _ at hEq
    rw [hNull, mul_eq_zero] at hEq
    exact hEq.resolve_left (by exact_mod_cast hz)

/-- The joint original length and physical leaf events form a measurable
partition of the true physical leaf event. -/
theorem originalOrdinaryMarked_sum_length (leaves : ℕ) :
    (∑' n : ℕ, criticalTreeMeasure (Real.pi / 2)
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves}) =
    criticalTreeMeasure (Real.pi / 2) {t | t.1.numLeaves = leaves} := by
  let E (n : ℕ) : Set FiniteTree :=
    {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    exact (measurable_ordinaryMarkedWordReadout
      (Set.to_countable {w : List (ℕ × ℕ) | w.length = n}).measurableSet).inter
        (ChildLaw.measurableSet_childSize leaves)
  have hDis : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun t hi hj => hne ?_
    exact hi.1.symm.trans hj.1
  have hUnion : (⋃ n, E n) = {t | t.1.numLeaves = leaves} := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨(ordinaryMarkedWordReadout t).length, rfl, h⟩⟩
  rw [← hUnion, measure_iUnion hDis hE]

end WP.V5.Brownian.BC.OrdinaryOffspring
