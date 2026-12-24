import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLexicographicDegree

/-! The original lexicographic law is the mixture of the actual root
masses and independently sampled complete child words, with no angular
approximations or synthetic underlying tree. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- Full ordered degree word from a vertex with the prescribed arity and
the complete ordered child words. -/
def ordinaryJoinDegreeWord (n : ℕ) (w : Fin n → List ℕ) : List ℕ :=
  n :: (List.ofFn w).flatten

/-- The degree word of the original unconditioned ordinary half-type tree. -/
def originalOrdinaryDegreeWordLaw : Measure (List ℕ) :=
  (criticalTreeMeasure (Real.pi / 2)).map ordinaryDegreeWordReadout

/-- The independent child-word distribution at a specified root arity. -/
def ordinaryIndependentWordAtDegree (n : ℕ) : Measure (List ℕ) :=
  (Measure.pi fun _ : Fin n => originalOrdinaryDegreeWordLaw).map (ordinaryJoinDegreeWord n)

private theorem ordinaryRootJointComponent_map_degreeWord (p : OrdinaryRootTag) :
    (ordinaryRootJointComponent p).map (ordinaryForestWords ordinaryDegreeWordReadout) =
      (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) •
        ordinaryIndependentWordAtDegree (ordinaryRootBlackOrder p).length := by
  let b := ordinaryRootTagPatch p
  let n := (ordinaryRootBlackOrder p).length
  let J := OrdinaryRootBlackSlot p.1 p.2
  let μ : Measure (Coordinates p.1) :=
    patchWeight ⟨p.1, p.2.map Sum.inr⟩ • patchCellMeasure ⟨p.1, p.2.map Sum.inr⟩
  let ν := Measure.pi fun _ : J => criticalTreeMeasure (Real.pi / 2)
  let includeRoot (z : Coordinates p.1 × (J → FiniteTree)) : OrdinaryRootForest := ⟨p, z⟩
  let enumerate (y : J → FiniteTree) (i : Fin n) := y (ordinaryRootBlackOrderEquiv p i)
  let words (y : Fin n → FiniteTree) (i : Fin n) := ordinaryDegreeWordReadout (y i)
  let word := ordinaryJoinDegreeWord n
  have hInclude : Measurable includeRoot :=
    WP.V5.BC.measurable_sigma_inclusion
      (B := fun p : OrdinaryRootTag => Coordinates p.1 ×
        (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)) p
  have hEnum : Measurable enumerate :=
    Measurable.of_eval fun i => measurable_pi_apply (ordinaryRootBlackOrderEquiv p i)
  have hWords : Measurable words := Measurable.of_eval fun j =>
    measurable_ordinaryDegreeWordReadout.comp (measurable_pi_apply j)
  have hWord : Measurable word := measurable_of_countable _
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have : IsProbabilityMeasure ν := inferInstance
  have hRootWord : (ordinaryForestWords ordinaryDegreeWordReadout ∘ includeRoot) =
      word ∘ words ∘ enumerate ∘ Prod.snd := by
    funext x
    let order := ordinaryRootBlackOrder p
    let read (j : J) := ordinaryDegreeWordReadout (x.2 j)
    have hList : List.ofFn (words (enumerate x.2)) = order.map read := by
      have h := List.ofFn_getElem_eq_map order read
      exact (congrArg List.ofFn (funext fun i => by
        change read (ordinaryRootBlackOrderEquiv p i) = _
        rw [ordinaryRootBlackOrderEquiv_apply]
        rfl)).trans h
    change order.length :: order.flatMap read =
      order.length :: (List.ofFn (words (enumerate x.2))).flatten
    have hFlat (l : List J) : l.flatMap read = (l.map read).flatten := by
      induction l with
      | nil => rfl
      | cons j tail ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
    rw [hList, hFlat]
  change ((μ.prod ν).map includeRoot).map
    (ordinaryForestWords ordinaryDegreeWordReadout) = _
  have hForestWord := measurable_ordinaryForestWords measurable_ordinaryDegreeWordReadout
  rw [Measure.map_map hForestWord hInclude, hRootWord]
  change (μ.prod ν).map ((word ∘ (words ∘ enumerate)) ∘ Prod.snd) = _
  rw [← Measure.map_map (hWord.comp (hWords.comp hEnum)) measurable_snd,
    Measure.map_snd_prod, Measure.map_smul _ (hWord.comp (hWords.comp hEnum)).aemeasurable,
    ← Measure.map_map hWord (hWords.comp hEnum), ← Measure.map_map hWords hEnum]
  have hEnumLaw : ν.map enumerate =
      Measure.pi (fun _ : Fin n => criticalTreeMeasure (Real.pi / 2)) :=
    ordinaryRootBlackOrder_product_law p
  rw [hEnumLaw]
  have hWordsLaw :
      (Measure.pi (fun _ : Fin n => criticalTreeMeasure (Real.pi / 2))).map words =
        Measure.pi (fun _ : Fin n => originalOrdinaryDegreeWordLaw) :=
    Measure.pi_map_pi (fun _ => measurable_ordinaryDegreeWordReadout.aemeasurable)
  rw [hWordsLaw]
  change μ univ • ordinaryIndependentWordAtDegree n =
    (patchWeight b * patchAngularVolume b) • ordinaryIndependentWordAtDegree n
  have hRootMass : μ univ = patchWeight b * patchAngularVolume b := by
    change (patchWeight b • patchCellMeasure b) univ = _
    rw [Measure.smul_apply, smul_eq_mul, patchAngularVolume]
  rw [hRootMass]

/-- Exact distributional recursion of the original finite ordinary
offspring word, with its actual measured root tags and physical arities. -/
theorem originalOrdinaryDegreeWordLaw_eq_root_mixture :
    originalOrdinaryDegreeWordLaw =
      Measure.sum (fun p : OrdinaryRootTag =>
        (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) •
          ordinaryIndependentWordAtDegree (ordinaryRootBlackOrder p).length) := by
  rw [originalOrdinaryDegreeWordLaw,
    ordinaryCriticalHalf_map_degreeWord_branching,
    Measure.map_sum
      (measurable_ordinaryForestWords measurable_ordinaryDegreeWordReadout).aemeasurable]
  exact congrArg Measure.sum (funext ordinaryRootJointComponent_map_degreeWord)

/-- The original ordered exploration word follows the exact offspring
recursion with the original Budd–Curien coefficients. -/
theorem originalOrdinaryDegreeWordLaw_eq_offspring_mixture :
    originalOrdinaryDegreeWordLaw =
      Measure.sum (fun k : ℕ => rawOffspringWeight k • ordinaryIndependentWordAtDegree k) := by
  classical
  rw [originalOrdinaryDegreeWordLaw_eq_root_mixture]
  ext U hU
  rw [Measure.sum_apply _ hU, Measure.sum_apply _ hU]
  simp only [Measure.smul_apply, smul_eq_mul]
  let arity (p : OrdinaryRootTag) := (ordinaryRootBlackOrder p).length
  let mass (p : OrdinaryRootTag) :=
    patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
  let child (k : ℕ) := ordinaryIndependentWordAtDegree k U
  have hMass (k : ℕ) : (∑' p, if arity p = k then mass p else 0) = rawOffspringWeight k := by
    simpa only [arity, mass, ordinaryRootBlackOrder_length] using ordinaryRootTag_mass_at_arity k
  change (∑' p, mass p * child (arity p)) = ∑' k, rawOffspringWeight k * child k
  calc
    (∑' p, mass p * child (arity p)) =
        ∑' p, ∑' k, (if arity p = k then mass p else 0) * child k := by
      apply tsum_congr
      intro p
      rw [tsum_eq_single (arity p)]
      · simp
      · intro k hk
        simp [Ne.symm hk]
    _ = ∑' k, ∑' p, (if arity p = k then mass p else 0) * child k := ENNReal.tsum_comm
    _ = ∑' k, rawOffspringWeight k * child k := by
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_mul_right, hMass]

end WP.V5.Brownian.BC.OrdinaryOffspring
