import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityExcursionLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.SizeConditioning

/-! For the original angular tree at a fixed leaf count, the actual arity
law is the exact mixture of the original jointly conditioned cyclic laws. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)
private abbrev Word := List (ℕ × ℕ)
private abbrev originalSize (t : FiniteTree) := (ordinaryMarkedWordReadout t).length

/-- Read a genuine ordinary path at the length of the original full marked word. -/
def originalOrdinaryTreeArityPath (t : FiniteTree) : Path :=
  originalOrdinaryMarkedListArity (originalSize t) (ordinaryMarkedWordReadout t)

theorem measurable_originalOrdinaryTreeArityPath : Measurable originalOrdinaryTreeArityPath :=
  (measurable_of_countable (fun w : Word => originalOrdinaryMarkedListArity w.length w)).comp
    measurable_ordinaryMarkedWordReadout

private theorem measurable_originalSize : Measurable originalSize :=
  (measurable_of_countable List.length).comp measurable_ordinaryMarkedWordReadout

/-- The two simultaneous genuine size restrictions give the corresponding cyclic arity law. -/
theorem originalOrdinaryArityPath_restrict_length_leaves
    (p : ProbabilityMeasure Path) (leaves n : ℕ) (hLeaves : 0 < leaves) :
    let ν := ordinaryChildLaw
    let N := {t : FiniteTree | originalSize t = n ∧ t.1.numLeaves = leaves}
    (ν.restrict N).map originalOrdinaryTreeArityPath =
      ν N • (actualMarkedBridgeCycleArityProbability p n (-1, leaves) : Measure Path) := by
  intro ν N
  by_cases hz : ν N = 0
  · rw [Measure.restrict_eq_zero.2 hz, Measure.map_zero, hz, zero_smul]
  have hNge : leaves ≤ n := by
    by_contra! h
    exact hz (originalOrdinaryMarked_length_leaves_zero_of_lt h)
  let : NeZero n := ⟨(hLeaves.trans_le hNge).ne'⟩
  let Z : Set (Fin n → ℕ × ℕ) := {x | actualMarkedWordSum x = (-1, (leaves : ℤ))}
  let A := (actualMarkedWordProbability n) Z
  let W : Set Word := {w | w.length = n ∧ (w.map Prod.snd).sum = leaves}
  let Wn : Set Word := {w | w.length = n}
  let Ln : Set FiniteTree := {t | t.1.numLeaves = leaves}
  let Rn : Set FiniteTree := {t | originalSize t = n}
  have hMeas : MeasurableSet Rn := measurable_originalSize (measurableSet_singleton _)
  have hWn : MeasurableSet Wn := Wn.to_countable.measurableSet
  have hLMeas : MeasurableSet Ln := ChildLaw.measurableSet_childSize _
  have hW : (ν.restrict N).map ordinaryMarkedWordReadout =
      originalOrdinaryMarkedWordLaw.restrict W := by
    change (ν.restrict (Rn ∩ Ln)).map _ = _
    rw [← Measure.restrict_restrict hMeas]
    change ((ν.restrict Ln).restrict (ordinaryMarkedWordReadout ⁻¹' Wn)).map _ = _
    rw [← Measure.restrict_map measurable_ordinaryMarkedWordReadout hWn]
    change (((criticalTreeMeasure (Real.pi / 2)).restrict
      {t | t.1.numLeaves = leaves}).map ordinaryMarkedWordReadout).restrict Wn = _
    rw [originalOrdinaryCriticalTree_map_markedWord_restrict_leaves leaves,
      Measure.restrict_restrict hWn]
    rfl
  have hPoint : (n : ℝ≥0∞) * ν N = A := by
    have hF := originalOrdinaryCriticalTree_length_leaf_mass_mul (n := n) leaves
    have hZ : Z =
        {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧
          ∑ i, (x i).2 = leaves} := by
      ext x
      change (∑ i, actualBCMarkedOffspringStep (x i)) = (-1, (leaves : ℤ)) ↔ _
      rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      change (∑ i, ordinaryMarkedIncrement x i) = -1 ∧
        (∑ i, ((x i).2 : ℤ)) = (leaves : ℤ) ↔
        bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves
      rw [← Nat.cast_sum, bridgeWordWalk_length]
      simp only [Int.natCast_inj]
    change (n : ℝ≥0∞) * ν N = (actualMarkedWordProbability n) Z
    rw [hZ]
    exact hF
  have hAnz : A ≠ 0 := by
    rw [← hPoint]
    exact mul_ne_zero (by exact_mod_cast (NeZero.ne n)) hz
  have hAtop : A ≠ ∞ := by
    have := actualBCMarkedOffspring_probability
    change (Measure.pi fun _ : Fin n => actualBCMarkedOffspring) Z ≠ ∞
    exact measure_ne_top _ _
  have hPos : 0 < actualMarkedBridgePointMass n (-1, (leaves : ℤ)) :=
    ENNReal.toReal_pos hAnz hAtop
  have hScalar : ν N * (A⁻¹ * n) = 1 := by
    rw [show ν N * (A⁻¹ * n) = A⁻¹ * ((n : ℝ≥0∞) * ν N) by ac_rfl, hPoint,
      ENNReal.inv_mul_cancel hAnz hAtop]
  let F := originalOrdinaryMarkedListArity n ∘ ordinaryMarkedWordReadout
  have hEq : originalOrdinaryTreeArityPath =ᵐ[ν.restrict N] F := by
    have hSet : MeasurableSet N := hMeas.inter hLMeas
    filter_upwards [ae_restrict_mem hSet] with t ht
    change originalOrdinaryMarkedListArity (originalSize t) (ordinaryMarkedWordReadout t) =
      originalOrdinaryMarkedListArity n (ordinaryMarkedWordReadout t)
    rw [ht.1]
  have hF : Measurable (originalOrdinaryMarkedListArity n) := measurable_of_countable _
  rw [Measure.map_congr hEq]
  change (ν.restrict N).map (_ ∘ _) = _
  rw [← Measure.map_map hF measurable_ordinaryMarkedWordReadout, hW,
    actualMarkedBridgeCycleArityProbability_eq_ordinary p leaves hPos, smul_smul]
  change _ = (ν N * (A⁻¹ * n)) • _
  rw [hScalar, one_smul]

/-- Under exact conditioning on the original physical leaf count, the
length fibres retain their true angular masses and arity bridge laws. -/
theorem originalOrdinaryTreeArityPath_conditionedChild_mixture
    (p : ProbabilityMeasure Path) (leaves : ℕ) (hLeaves : 0 < leaves) :
    (ChildLaw.conditionedChild leaves).map originalOrdinaryTreeArityPath =
      Measure.sum fun n : ℕ =>
        ChildLaw.conditionedChild leaves {t | originalSize t = n} •
          (actualMarkedBridgeCycleArityProbability p n (-1, leaves) : Measure Path) := by
  let ν := ChildLaw.conditionedChild leaves
  let E (n : ℕ) := {t : FiniteTree | originalSize t = n}
  have hMeas (n : ℕ) : MeasurableSet (E n) := measurable_originalSize (measurableSet_singleton _)
  have hDisj : Pairwise (fun n m => Disjoint (E n) (E m)) := by
    intro n m hne
    rw [Set.disjoint_left]
    exact fun t (hn : originalSize t = n) (hm : originalSize t = m) => hne (hn.symm.trans hm)
  have hAll : (⋃ n, E n) = univ := by
    ext t
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨originalSize t, rfl⟩⟩
  have hBranch (n : ℕ) : (ν.restrict (E n)).map originalOrdinaryTreeArityPath =
      ν (E n) • (actualMarkedBridgeCycleArityProbability p n (-1, leaves) : Measure Path) := by
    change (((ordinaryLeafMass leaves)⁻¹ • (ordinaryChildLaw.restrict
      {t | t.1.numLeaves = leaves})).restrict (E n)).map originalOrdinaryTreeArityPath =
      (((ordinaryLeafMass leaves)⁻¹ • (ordinaryChildLaw.restrict
        {t | t.1.numLeaves = leaves})) (E n)) • _
    rw [Measure.restrict_smul, Measure.restrict_restrict (hMeas n),
      Measure.map_smul _ measurable_originalOrdinaryTreeArityPath.aemeasurable,
      Measure.smul_apply, Measure.restrict_apply (hMeas n)]
    have hSet : E n ∩ {t : FiniteTree | t.1.numLeaves = leaves} =
        {t | originalSize t = n ∧ t.1.numLeaves = leaves} := rfl
    rw [hSet, originalOrdinaryArityPath_restrict_length_leaves p leaves n hLeaves, smul_smul]
    rfl
  ext U hU
  rw [Measure.map_apply measurable_originalOrdinaryTreeArityPath hU, Measure.sum_apply _ hU]
  have hU' := measurable_originalOrdinaryTreeArityPath hU
  have hPartition := congrArg (fun m : Measure FiniteTree =>
    m (originalOrdinaryTreeArityPath ⁻¹' U)) (Measure.restrict_iUnion (μ := ν) hDisj hMeas)
  rw [hAll, Measure.restrict_univ, Measure.sum_apply _ hU'] at hPartition
  rw [hPartition]
  apply tsum_congr
  intro n
  rw [← Measure.map_apply measurable_originalOrdinaryTreeArityPath hU, hBranch]

end WP.V5.Brownian.BC.OrdinaryOffspring
