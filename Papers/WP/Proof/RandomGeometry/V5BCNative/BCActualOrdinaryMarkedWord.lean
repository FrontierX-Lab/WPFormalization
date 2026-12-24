import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLeafMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLexicographicDegree
import Mathlib.Algebra.BigOperators.Fin

/-! Read both the arity and the physical red mark at every actual ordinary
vertex. The total red mark is exactly the original number of leaves. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The actual root's black arity and its red mark, respectively. -/
def ordinaryRootDegreeMark (p : OrdinaryRootTag) : ℕ × ℕ :=
  ((ordinaryRootBlackOrder p).length, redBit (ordinaryRootTagPatch p))

instance ordinaryMarkedWord_measurableSpace : MeasurableSpace (List (ℕ × ℕ)) := ⊤

instance ordinaryMarkedWord_measurableSingleton : MeasurableSingletonClass (List (ℕ × ℕ)) :=
  ⟨fun _ => trivial⟩

/-- Retain the root mark and the original ordered child words. -/
def ordinaryMarkedForestWords (words : FiniteTree → List (ℕ × ℕ)) (root : OrdinaryRootForest) :
    List (ℕ × ℕ) :=
  ordinaryRootDegreeMark root.1 :: (ordinaryRootBlackOrder root.1).flatMap
    fun j => words (root.2.2 j)

theorem measurable_ordinaryMarkedForestWords {words : FiniteTree → List (ℕ × ℕ)}
    (hWords : Measurable words) : Measurable (ordinaryMarkedForestWords words) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let J := OrdinaryRootBlackSlot p.1 p.2
  let X := Coordinates p.1 × (J → FiniteTree)
  let child (j : J) (x : X) := words (x.2 j)
  have hChild (j : J) : Measurable (child j) :=
    hWords.comp ((measurable_pi_apply j).comp measurable_snd)
  have hFlat (l : List J) : Measurable (fun x : X => l.flatMap fun j => child j x) := by
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      have hAppend : Measurable (fun z : List (ℕ × ℕ) × List (ℕ × ℕ) => z.1 ++ z.2) :=
        measurable_of_countable _
      exact hAppend.comp ((hChild j).prodMk ih)
  have hCons : Measurable (List.cons (ordinaryRootDegreeMark p)) := measurable_of_countable _
  exact hCons.comp (hFlat (ordinaryRootBlackOrder p))

/-- Finite-depth readout of the original marked degree word. -/
def ordinaryBoundedMarkedWord : ℕ → FiniteTree → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, t => ordinaryMarkedForestWords (ordinaryBoundedMarkedWord n) (ordinaryRootReadout t)

theorem measurable_ordinaryBoundedMarkedWord (n : ℕ) :
    Measurable (ordinaryBoundedMarkedWord n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_ordinaryMarkedForestWords ih).comp
      measurable_ordinaryRootReadout

/-- The degree word with the red leaf count at every original vertex. -/
def ordinaryMarkedWordReadout (t : FiniteTree) : List (ℕ × ℕ) :=
  ordinaryBoundedMarkedWord t.1.numLeaves t

theorem measurable_ordinaryMarkedWordReadout : Measurable ordinaryMarkedWordReadout :=
  WP.V5.BC.measurable_sigma_sections _ fun s =>
    (measurable_ordinaryBoundedMarkedWord s.numLeaves).comp (WP.V5.BC.measurable_sigma_inclusion s)

private theorem map_fst_flatMap_marks {J : Type*} (l : List J) (w : J → List (ℕ × ℕ)) :
    (l.flatMap w).map Prod.fst = l.flatMap fun j => (w j).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.flatMap_cons, List.map_append, ih]

/-- Forgetting the red marks gives the exact original degree word. -/
theorem ordinaryBoundedMarkedWord_map_fst (n : ℕ) (t : FiniteTree) :
    (ordinaryBoundedMarkedWord n t).map Prod.fst = ordinaryBoundedDegreeWord n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [ordinaryBoundedMarkedWord, ordinaryBoundedDegreeWord, ordinaryMarkedForestWords,
      ordinaryForestWords, List.map_cons, map_fst_flatMap_marks]
    simp only [ordinaryRootDegreeMark, ih]

/-- Forgetting the red marks leaves the unchanged actual exploration word. -/
theorem ordinaryMarkedWordReadout_map_fst (t : FiniteTree) :
    (ordinaryMarkedWordReadout t).map Prod.fst = ordinaryDegreeWordReadout t :=
  ordinaryBoundedMarkedWord_map_fst t.1.numLeaves t

private theorem sum_redMarks_flatMap {J : Type*} (l : List J) (w : J → List (ℕ × ℕ)) :
    ((l.flatMap w).map Prod.snd).sum = (l.map fun j => ((w j).map Prod.snd).sum).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem ordinaryRootBlackOrder_sum (p : OrdinaryRootTag)
    (f : OrdinaryRootBlackSlot p.1 p.2 → ℕ) :
    ((ordinaryRootBlackOrder p).map f).sum = ∑ j, f j := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Equiv.sum_comp (ordinaryRootBlackOrderEquiv p) f

private theorem ordinaryBoundedMarkedWord_red_sum (n : ℕ) (t : OrdinaryExplorationTree)
    (hSize : t.val.val.1.numLeaves ≤ n) :
    ((ordinaryBoundedMarkedWord n t.val.val).map Prod.snd).sum = t.val.val.1.numLeaves := by
  induction n generalizing t with
  | zero => have h := t.val.val.1.numLeaves_pos; omega
  | succ n ih =>
    rw [ordinaryBoundedMarkedWord, ordinaryMarkedForestWords, List.map_cons, List.sum_cons,
      sum_redMarks_flatMap, ordinaryRootBlackOrder_sum]
    let r := ordinaryRootReadout t.val.val
    have hChildren (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
        ((ordinaryBoundedMarkedWord n (r.2.2 j)).map Prod.snd).sum =
          (r.2.2 j).1.numLeaves := by
      obtain ⟨hStrict, hRight, hLt⟩ := ordinaryRootReadout_child_strict_and_size t j
      change (r.2.2 j).1.numLeaves < t.val.val.1.numLeaves at hLt
      have hBound : (r.2.2 j).1.numLeaves ≤ n := Nat.le_of_lt_succ (hLt.trans_le hSize)
      exact ih ⟨⟨r.2.2 j, hStrict⟩, hRight⟩ hBound
    change redBit (ordinaryRootTagPatch r.1) +
      (∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
        ((ordinaryBoundedMarkedWord n (r.2.2 j)).map Prod.snd).sum) = _
    simp only [hChildren]
    exact (ordinaryRootReadout_numLeaves_eq_red_add_black t.val).symm

/-- Summing the red marks of the true ordered word recovers the original
physical leaf count on the strict full-measure ordinary tree space. -/
theorem ordinaryMarkedWordReadout_red_sum (t : OrdinaryExplorationTree) :
    ((ordinaryMarkedWordReadout t.val.val).map Prod.snd).sum = t.val.val.1.numLeaves :=
  ordinaryBoundedMarkedWord_red_sum t.val.val.1.numLeaves t le_rfl

private theorem ordinaryBoundedMarkedWord_eq_of_budgets (n m : ℕ) (t : OrdinaryExplorationTree)
    (hN : t.val.val.1.numLeaves ≤ n) (hM : t.val.val.1.numLeaves ≤ m) :
    ordinaryBoundedMarkedWord n t.val.val = ordinaryBoundedMarkedWord m t.val.val := by
  induction n generalizing m t with
  | zero => have h := t.val.val.1.numLeaves_pos; omega
  | succ n ih =>
    cases m with
    | zero => have h := t.val.val.1.numLeaves_pos; omega
    | succ m =>
      let r := ordinaryRootReadout t.val.val
      have hRec (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
          ordinaryBoundedMarkedWord n (r.2.2 j) = ordinaryBoundedMarkedWord m (r.2.2 j) := by
        obtain ⟨hStrict, hRight, hLt⟩ := ordinaryRootReadout_child_strict_and_size t j
        exact ih m ⟨⟨r.2.2 j, hStrict⟩, hRight⟩
          (Nat.le_of_lt_succ (hLt.trans_le hN)) (Nat.le_of_lt_succ (hLt.trans_le hM))
      change ordinaryMarkedForestWords (ordinaryBoundedMarkedWord n) r =
        ordinaryMarkedForestWords (ordinaryBoundedMarkedWord m) r
      simp only [ordinaryMarkedForestWords, funext hRec]

/-- The full marked word follows the exact root recursion on the same
physical black children as the original angle tree. -/
theorem ordinaryMarkedWordReadout_eq_throughRoot (t : OrdinaryExplorationTree) :
    ordinaryMarkedWordReadout t.val.val =
      ordinaryMarkedForestWords ordinaryMarkedWordReadout (ordinaryRootReadout t.val.val) := by
  let r := ordinaryRootReadout t.val.val
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero t.val.val.1.numLeaves_pos.ne'
  have hRec (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
      ordinaryBoundedMarkedWord n (r.2.2 j) = ordinaryMarkedWordReadout (r.2.2 j) := by
    obtain ⟨hStrict, hRight, hLt⟩ := ordinaryRootReadout_child_strict_and_size t j
    change (r.2.2 j).1.numLeaves < t.val.val.1.numLeaves at hLt
    rw [hn] at hLt
    exact ordinaryBoundedMarkedWord_eq_of_budgets n _ ⟨⟨r.2.2 j, hStrict⟩, hRight⟩
      (Nat.le_of_lt_succ hLt) le_rfl
  change ordinaryBoundedMarkedWord t.val.val.1.numLeaves t.val.val =
    ordinaryMarkedForestWords ordinaryMarkedWordReadout r
  rw [hn, ordinaryBoundedMarkedWord]
  change ordinaryMarkedForestWords (ordinaryBoundedMarkedWord n) r = _
  simp only [ordinaryMarkedForestWords, funext hRec]

/-- The two measured observations are the same on the unchanged angular
law, including the root marks that determine its leaf conditioning. -/
theorem ordinaryMarkedWordReadout_ae_eq_throughRoot :
    ordinaryMarkedWordReadout =ᵐ[criticalTreeMeasure (Real.pi / 2)]
      ordinaryMarkedForestWords ordinaryMarkedWordReadout ∘ ordinaryRootReadout := by
  filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
    criticalOrdinaryHalf_ae_noRightCubicAngles] with t hs hr
  exact ordinaryMarkedWordReadout_eq_throughRoot ⟨⟨t, hs⟩, hr⟩

/-- Restriction by the original physical leaf count becomes restriction
by the total red mark in the actual ordered word law. -/
theorem originalOrdinaryCriticalTree_map_markedWord_restrict_leaves (n : ℕ) :
    ((criticalTreeMeasure (Real.pi / 2)).restrict {t | t.1.numLeaves = n}).map
        ordinaryMarkedWordReadout =
      ((criticalTreeMeasure (Real.pi / 2)).map ordinaryMarkedWordReadout).restrict
        {w | (w.map Prod.snd).sum = n} := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let E : Set (List (ℕ × ℕ)) := {w | (w.map Prod.snd).sum = n}
  have hEq : {t : FiniteTree | t.1.numLeaves = n} =ᵐ[μ] ordinaryMarkedWordReadout ⁻¹' E := by
    filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
      criticalOrdinaryHalf_ae_noRightCubicAngles] with t hs hr
    apply propext
    change t.1.numLeaves = n ↔ ((ordinaryMarkedWordReadout t).map Prod.snd).sum = n
    rw [ordinaryMarkedWordReadout_red_sum ⟨⟨t, hs⟩, hr⟩]
  change (μ.restrict {t | t.1.numLeaves = n}).map ordinaryMarkedWordReadout =
    (μ.map ordinaryMarkedWordReadout).restrict E
  rw [Measure.restrict_congr_set hEq,
    Measure.restrict_map measurable_ordinaryMarkedWordReadout E.to_countable.measurableSet]

end WP.V5.Brownian.BC.OrdinaryOffspring
