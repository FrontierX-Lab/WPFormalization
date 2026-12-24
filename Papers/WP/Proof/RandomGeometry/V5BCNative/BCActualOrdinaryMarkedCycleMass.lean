import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordConditional

/-! The finite cyclic first-passage identity preserves the original total
red-leaf mark, even when each mark and offspring count are dependent. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

private def ordinaryMarkedShift {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℕ × ℕ) :
    Fin n → ℕ × ℕ := fun j => x (i + j)

/-- The ordinary walk increment from a physical arity and red mark. -/
def ordinaryMarkedIncrement {n : ℕ} (x : Fin n → ℕ × ℕ) (i : Fin n) : ℤ :=
  ((x i).1 : ℤ) - 1

private theorem ordinaryMarkedShift_walk {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℕ × ℕ)
    (m : ℕ) : bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift i x)) m =
      ∑ k ∈ Finset.range m, ordinaryMarkedIncrement x (Fin.ofNat n ((i.val + k) % n)) := by
  unfold bridgeWordWalk
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (ordinaryMarkedIncrement x)
  apply Fin.ext
  change (i.val + k % n) % n = ((i.val + k) % n) % n
  rw [Nat.mod_mod, Nat.add_mod_mod]

private theorem ordinaryMarkedShift_marks {n : ℕ} [NeZero n] (i : Fin n)
    (x : Fin n → ℕ × ℕ) : (∑ j, (ordinaryMarkedShift i x j).2) = ∑ j, (x j).2 :=
  Equiv.sum_comp (Equiv.addLeft i) (fun j => (x j).2)

private theorem ordinaryMarkedShift_ends {n : ℕ} [NeZero n] (i : Fin n)
    (x : Fin n → ℕ × ℕ) :
    bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift i x)) n =
      bridgeWordWalk (ordinaryMarkedIncrement x) n := by
  rw [bridgeWordWalk_length, bridgeWordWalk_length]
  exact Equiv.sum_comp (Equiv.addLeft i) (ordinaryMarkedIncrement x)

/-- Exactly one shift of each `-1` bridge with the prescribed red total
first reaches `-1` at its final vertex. Mark correlations stay intact. -/
theorem ordinaryMarkedFirstPassage_probability_mul {n : ℕ} [NeZero n] (leaves : ℕ) :
    let ν := Measure.pi fun _ : Fin n => actualBCMarkedOffspring
    (n : ℝ≥0∞) * ν (ordinaryMarkedFirstPassage n leaves) =
      ν {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves} := by
  classical
  intro ν
  let A (i : Fin n) := ordinaryMarkedShift i ⁻¹' ordinaryMarkedFirstPassage n leaves
  let B : Set (Fin n → ℕ × ℕ) :=
    {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves}
  have hB (x : Fin n → ℕ × ℕ) (i : Fin n) (hx : x ∈ A i) : x ∈ B := by
    change ((bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift i x)) n = -1 ∧
      ∀ m : Fin n, 0 ≤ bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift i x)) m) ∧
      ∑ j, (ordinaryMarkedShift i x j).2 = leaves) at hx
    change bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ j, (x j).2 = leaves
    exact ⟨(ordinaryMarkedShift_ends i x).symm.trans hx.1.1,
      (ordinaryMarkedShift_marks i x).symm.trans hx.2⟩
  have hUnique (x : Fin n → ℕ × ℕ) (hx : x ∈ B) : ∃! i, x ∈ A i := by
    have hx' : bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ j, (x j).2 = leaves := hx
    obtain ⟨i, hi, hu⟩ := bridge_existsUnique_nonnegative_rotated_sums (NeZero.pos n)
      (fun j => ordinaryMarkedIncrement x (Fin.ofNat n j)) hx'.1
    have hEquiv (j : Fin n) : x ∈ A j ↔ ∀ m : Fin n,
        0 ≤ ∑ k ∈ Finset.range m.val, ordinaryMarkedIncrement x
          (Fin.ofNat n ((j.val + k) % n)) := by
      change ((bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift j x)) n = -1 ∧
        ∀ m : Fin n, 0 ≤ bridgeWordWalk (ordinaryMarkedIncrement (ordinaryMarkedShift j x)) m) ∧
        ∑ k, (ordinaryMarkedShift j x k).2 = leaves) ↔ _
      simp only [ordinaryMarkedShift_ends, hx'.1, true_and, ordinaryMarkedShift_marks, hx'.2,
        and_true, ordinaryMarkedShift_walk]
    exact ⟨i, (hEquiv i).mpr hi, fun j hj => hu j ((hEquiv j).mp hj)⟩
  have hUnion : (⋃ i, A i) = B := by
    ext x
    exact ⟨fun h => (mem_iUnion.mp h).elim fun i hi => hB x i hi,
      fun h => let ⟨i, hi, _⟩ := hUnique x h; mem_iUnion.mpr ⟨i, hi⟩⟩
  have hDisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    obtain ⟨k, _, hOnly⟩ := hUnique x (hB x i hi)
    exact hij ((hOnly i hi).trans (hOnly j hj).symm)
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hMeas (i : Fin n) : MeasurableSet (A i) := (A i).to_countable.measurableSet
  have hMass (i : Fin n) : ν (A i) = ν (ordinaryMarkedFirstPassage n leaves) := by
    have hPres : MeasurePreserving (ordinaryMarkedShift i) ν ν :=
      (measurePreserving_piCongrLeft (fun _ : Fin n => actualBCMarkedOffspring)
        (Equiv.addLeft i)).symm
    exact hPres.measure_preimage
      (ordinaryMarkedFirstPassage n leaves).to_countable.measurableSet.nullMeasurableSet
  change _ = ν B
  rw [← hUnion, measure_iUnion hDisj hMeas]
  simp only [hMass, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The finite mass on the original complete marked word is the matching
original independent bridge mass divided by the cyclic factor. -/
theorem originalOrdinaryMarkedWordLaw_length_leaf_mass_mul {n : ℕ} [NeZero n] (leaves : ℕ) :
    let ν := Measure.pi fun _ : Fin n => actualBCMarkedOffspring
    (n : ℝ≥0∞) * originalOrdinaryMarkedWordLaw
        {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} =
      ν {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves} := by
  have hLaw := congrArg (fun μ : Measure (List (ℕ × ℕ)) => μ univ)
    (originalOrdinaryMarkedWordLaw_restrict_length_leaves (n := n) leaves)
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ] at hLaw
  dsimp only
  rw [hLaw]
  exact ordinaryMarkedFirstPassage_probability_mul leaves

/-- The original angular measure of a fixed traversal length and a fixed
physical leaf count is the original marked bridge mass times the factor
`1 / n` for the allowed first-passage rotation. -/
theorem originalOrdinaryCriticalTree_length_leaf_mass_mul {n : ℕ} [NeZero n] (leaves : ℕ) :
    let ν := Measure.pi fun _ : Fin n => actualBCMarkedOffspring
    (n : ℝ≥0∞) * criticalTreeMeasure (Real.pi / 2)
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} =
      ν {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves} := by
  dsimp only
  let μ := criticalTreeMeasure (Real.pi / 2)
  let L : Set FiniteTree := {t | t.1.numLeaves = leaves}
  let N : Set (List (ℕ × ℕ)) := {w | w.length = n}
  let R : Set (List (ℕ × ℕ)) := {w | (w.map Prod.snd).sum = leaves}
  have hN : MeasurableSet N := N.to_countable.measurableSet
  have hMap : ((μ.restrict L).restrict (ordinaryMarkedWordReadout ⁻¹' N)).map
      ordinaryMarkedWordReadout = originalOrdinaryMarkedWordLaw.restrict (N ∩ R) := by
    rw [← Measure.restrict_map measurable_ordinaryMarkedWordReadout hN]
    change ((μ.restrict {t | t.1.numLeaves = leaves}).map
      ordinaryMarkedWordReadout).restrict N = _
    rw [originalOrdinaryCriticalTree_map_markedWord_restrict_leaves, Measure.restrict_restrict hN]
    rfl
  have hMass := congrArg (fun m : Measure (List (ℕ × ℕ)) => m univ) hMap
  rw [Measure.map_apply measurable_ordinaryMarkedWordReadout MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Measure.restrict_apply (measurable_ordinaryMarkedWordReadout hN)] at hMass
  change (n : ℝ≥0∞) * μ (ordinaryMarkedWordReadout ⁻¹' N ∩ L) = _
  rw [hMass, univ_inter]
  exact originalOrdinaryMarkedWordLaw_length_leaf_mass_mul (n := n) leaves

end WP.V5.Brownian.BC.OrdinaryOffspring
