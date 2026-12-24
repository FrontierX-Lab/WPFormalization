import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOrderedRootLaw

/-! The original joint degree-and-leaf mark word has independent ordered
children, with the same original angular root weights. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- Join complete ordered child words below the specified actual mark. -/
def ordinaryJoinMarkedWord (mark : ℕ × ℕ) (w : Fin mark.1 → List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mark :: (List.ofFn w).flatten

/-- The original ordinary critical tree law of joint degree-and-leaf words. -/
def originalOrdinaryMarkedWordLaw : Measure (List (ℕ × ℕ)) :=
  (criticalTreeMeasure (Real.pi / 2)).map ordinaryMarkedWordReadout

/-- The product of the original complete child laws at a specified mark. -/
def ordinaryIndependentMarkedWord (mark : ℕ × ℕ) : Measure (List (ℕ × ℕ)) :=
  (Measure.pi fun _ : Fin mark.1 => originalOrdinaryMarkedWordLaw).map
    (ordinaryJoinMarkedWord mark)

private def ordinaryOrderedRootMarkedWord (r : OrdinaryOrderedRootForest) : List (ℕ × ℕ) :=
  ordinaryJoinMarkedWord (ordinaryRootDegreeMark r.1)
    (fun i => ordinaryMarkedWordReadout (r.2.2 i))

private theorem measurable_ordinaryOrderedRootMarkedWord :
    Measurable ordinaryOrderedRootMarkedWord := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let mark := ordinaryRootDegreeMark p
  have hWords : Measurable (fun (y : Fin mark.1 → FiniteTree) i =>
      ordinaryMarkedWordReadout (y i)) := Measurable.of_eval fun i =>
    measurable_ordinaryMarkedWordReadout.comp (measurable_pi_apply i)
  exact (measurable_of_countable (ordinaryJoinMarkedWord mark)).comp
    (hWords.comp measurable_snd)

private theorem ordinaryOrderedRootMarkedWord_of_root (r : OrdinaryRootForest) :
    ordinaryOrderedRootMarkedWord (ordinaryOrderRootForest r) =
      ordinaryMarkedForestWords ordinaryMarkedWordReadout r := by
  let order := ordinaryRootBlackOrder r.1
  let read (j : OrdinaryRootBlackSlot r.1.1 r.1.2) := ordinaryMarkedWordReadout (r.2.2 j)
  change ordinaryRootDegreeMark r.1 ::
      (List.ofFn (fun i => read (ordinaryRootBlackOrderEquiv r.1 i))).flatten =
    ordinaryRootDegreeMark r.1 :: order.flatMap read
  simp only [ordinaryRootBlackOrderEquiv_apply, List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map, List.flatten_eq_flatMap, List.flatMap_map]
  rfl

private theorem ordinaryOrderedRootJointComponent_map_markedWord (p : OrdinaryRootTag) :
    (ordinaryOrderedRootJointComponent p).map ordinaryOrderedRootMarkedWord =
      (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) •
        ordinaryIndependentMarkedWord (ordinaryRootDegreeMark p) := by
  let b := ordinaryRootTagPatch p
  let mark := ordinaryRootDegreeMark p
  let μ : Measure (Coordinates p.1) := patchWeight b • patchCellMeasure b
  let ν := Measure.pi fun _ : Fin mark.1 => criticalTreeMeasure (Real.pi / 2)
  let words (y : Fin mark.1 → FiniteTree) := fun i => ordinaryMarkedWordReadout (y i)
  let join := ordinaryJoinMarkedWord mark
  have hIn : Measurable (Sigma.mk p : _ → OrdinaryOrderedRootForest) :=
    WP.V5.BC.measurable_sigma_inclusion p
  have hWords : Measurable words := Measurable.of_eval fun i =>
    measurable_ordinaryMarkedWordReadout.comp (measurable_pi_apply i)
  have hJoin : Measurable join := measurable_of_countable _
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have : IsProbabilityMeasure ν := inferInstance
  change ((μ.prod ν).map (Sigma.mk p)).map ordinaryOrderedRootMarkedWord = _
  rw [Measure.map_map measurable_ordinaryOrderedRootMarkedWord hIn]
  change (μ.prod ν).map ((join ∘ words) ∘ Prod.snd) = _
  rw [← Measure.map_map (hJoin.comp hWords) measurable_snd, Measure.map_snd_prod,
    Measure.map_smul _ (hJoin.comp hWords).aemeasurable, ← Measure.map_map hJoin hWords]
  have hLaw : ν.map words = Measure.pi (fun _ : Fin mark.1 => originalOrdinaryMarkedWordLaw) :=
    Measure.pi_map_pi (fun _ => measurable_ordinaryMarkedWordReadout.aemeasurable)
  rw [hLaw]
  change (patchWeight b • patchCellMeasure b) univ • ordinaryIndependentMarkedWord mark = _
  rw [Measure.smul_apply, smul_eq_mul, patchAngularVolume]

/-- The original joint degree-and-leaf word law is the mixture of the
actual root tag masses and independent ordered children. -/
theorem originalOrdinaryMarkedWordLaw_eq_root_mixture :
    originalOrdinaryMarkedWordLaw =
      Measure.sum fun p : OrdinaryRootTag =>
        (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) •
          ordinaryIndependentMarkedWord (ordinaryRootDegreeMark p) := by
  have hRead : ordinaryMarkedWordReadout =ᵐ[criticalTreeMeasure (Real.pi / 2)]
      ordinaryOrderedRootMarkedWord ∘ (ordinaryOrderRootForest ∘ ordinaryRootReadout) := by
    filter_upwards [ordinaryMarkedWordReadout_ae_eq_throughRoot] with t ht
    exact ht.trans (ordinaryOrderedRootMarkedWord_of_root (ordinaryRootReadout t)).symm
  rw [originalOrdinaryMarkedWordLaw, Measure.map_congr hRead,
    ← Measure.map_map measurable_ordinaryOrderedRootMarkedWord
      (measurable_ordinaryOrderRootForest.comp measurable_ordinaryRootReadout),
    ordinaryCriticalHalf_map_orderedRootReadout,
    Measure.map_sum measurable_ordinaryOrderedRootMarkedWord.aemeasurable]
  simp_rw [ordinaryOrderedRootJointComponent_map_markedWord]

/-- Original offspring mass of an arity and red-leaf mark pair, summed over
exactly the original angular root patches with those two statistics. -/
def ordinaryMarkedOffspringWeight (mark : ℕ × ℕ) : ℝ≥0∞ :=
  ∑' p : OrdinaryRootTag, if ordinaryRootDegreeMark p = mark then
    patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p) else 0

/-- The exact marked recursion after grouping the real angular roots by
both their arity and their original leaf marks. -/
theorem originalOrdinaryMarkedWordLaw_eq_marked_mixture :
    originalOrdinaryMarkedWordLaw = Measure.sum fun mark : ℕ × ℕ =>
      ordinaryMarkedOffspringWeight mark • ordinaryIndependentMarkedWord mark := by
  classical
  rw [originalOrdinaryMarkedWordLaw_eq_root_mixture]
  ext U hU
  rw [Measure.sum_apply _ hU, Measure.sum_apply _ hU]
  simp only [Measure.smul_apply, smul_eq_mul]
  let mass (p : OrdinaryRootTag) :=
    patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
  let child (mark : ℕ × ℕ) := ordinaryIndependentMarkedWord mark U
  change (∑' p, mass p * child (ordinaryRootDegreeMark p)) =
    ∑' mark, ordinaryMarkedOffspringWeight mark * child mark
  calc
    (∑' p, mass p * child (ordinaryRootDegreeMark p)) =
        ∑' p, ∑' mark, (if ordinaryRootDegreeMark p = mark then mass p else 0) * child mark := by
      apply tsum_congr
      intro p
      rw [tsum_eq_single (ordinaryRootDegreeMark p)]
      · simp
      · intro mark hm
        simp [Ne.symm hm]
    _ = ∑' mark, ∑' p, (if ordinaryRootDegreeMark p = mark then mass p else 0) * child mark :=
      ENNReal.tsum_comm
    _ = ∑' mark, ordinaryMarkedOffspringWeight mark * child mark := by
      apply tsum_congr
      intro mark
      rw [ENNReal.tsum_mul_right]
      rfl

/-- Summing out the original red mark gives the unchanged offspring law. -/
theorem ordinaryMarkedOffspringWeight_arity_marginal (k : ℕ) :
    (∑' e : ℕ, ordinaryMarkedOffspringWeight (k, e)) = rawOffspringWeight k := by
  classical
  rw [← ordinaryRootTag_mass_at_arity k]
  unfold ordinaryMarkedOffspringWeight
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro p
  let mass := patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
  let a := ordinaryRootDegreeMark p
  have hA : a.1 = blackPorts (ordinaryRootTagPatch p) - 1 := ordinaryRootBlackOrder_length p
  change (∑' e : ℕ, if a = (k, e) then mass else 0) =
    if blackPorts (ordinaryRootTagPatch p) - 1 = k then mass else 0
  simp only [← hA, Prod.ext_iff]
  by_cases h : a.1 = k
  · simp only [h, true_and, ↓reduceIte]
    rw [tsum_eq_single a.2]
    · simp
    · intro i hi
      simp [Ne.symm hi]
  · simp [h]

/-- There is at most one outgoing original red leaf at each retained vertex. -/
theorem ordinaryMarkedOffspringWeight_eq_zero_of_two_le (k e : ℕ) (he : 2 ≤ e) :
    ordinaryMarkedOffspringWeight (k, e) = 0 := by
  unfold ordinaryMarkedOffspringWeight
  have hNe (p : OrdinaryRootTag) : ordinaryRootDegreeMark p ≠ (k, e) := by
    intro hp
    have hBit : (ordinaryRootDegreeMark p).2 ≤ 1 := by
      obtain ⟨s, red⟩ := p
      cases red <;> simp [ordinaryRootDegreeMark, ordinaryRootTagPatch, redBit]
    rw [hp] at hBit
    omega
  simp [hNe]

/-- The original joint offspring and leaf-mark law of one ordinary vertex. -/
def actualBCMarkedOffspring : Measure (ℕ × ℕ) :=
  Measure.sum fun mark : ℕ × ℕ => ordinaryMarkedOffspringWeight mark • Measure.dirac mark

/-- Its atoms have exactly the original angular root masses. -/
theorem actualBCMarkedOffspring_atom (mark : ℕ × ℕ) :
    actualBCMarkedOffspring {mark} = ordinaryMarkedOffspringWeight mark := by
  rw [actualBCMarkedOffspring, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single mark]
  · simp
  · intro u hu
    simp [hu]

/-- The true joint offspring and red-mark law has total mass one. -/
theorem actualBCMarkedOffspring_probability : IsProbabilityMeasure actualBCMarkedOffspring := by
  constructor
  rw [actualBCMarkedOffspring, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.tsum_prod']
  simp_rw [ordinaryMarkedOffspringWeight_arity_marginal]
  exact original_unmarked_offspring_total_one

end WP.V5.Brownian.BC.OrdinaryOffspring
