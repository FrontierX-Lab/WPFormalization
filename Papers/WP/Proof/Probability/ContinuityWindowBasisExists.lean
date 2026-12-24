import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

/-! An actual countable semiring of relatively compact continuity windows. -/
noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Classical

section Basis
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- All precompact open sets with null frontier form a topological basis. -/
lemma isTopologicalBasis_null_frontier_precompact (ν : Measure E) [SFinite ν] :
    IsTopologicalBasis {U : Set E | IsOpen U ∧ IsCompact (closure U) ∧ ν (frontier U) = 0} := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x U hx hU
  obtain ⟨V, hV, hxV, hVc⟩ := exists_isOpen_mem_isCompact_closure x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hV) x ⟨hx, hxV⟩
  obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening ν {x} hε
  rw [Metric.thickening_singleton] at hnull
  have hsub : Metric.ball x r ⊆ U ∩ V := (Metric.ball_subset_ball hr.2.le).trans hball
  refine ⟨Metric.ball x r, ⟨Metric.isOpen_ball, ?_, hnull⟩, Metric.mem_ball_self hr.1,
    hsub.trans inter_subset_left⟩
  exact hVc.of_isClosed_subset isClosed_closure (closure_mono (hsub.trans inter_subset_right))

lemma exists_countable_null_frontier_precompact_basis (ν : Measure E) [SFinite ν] :
    ∃ S : Set (Set E), S.Countable ∧ IsTopologicalBasis S ∧
      ∀ U ∈ S, IsOpen U ∧ IsCompact (closure U) ∧ ν (frontier U) = 0 := by
  obtain ⟨S, hS, hSc, hSb⟩ := (isTopologicalBasis_null_frontier_precompact ν).exists_countable
  exact ⟨S, hSc, hSb, hS⟩

end Basis

section WindowClosure
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

private def emptyContinuityWindow : RelCompactBorelWindow E where
  carrier := ∅
  measurableSet := MeasurableSet.empty
  compactClosure := by simpa only [closure_empty] using isCompact_empty

private def interContinuityWindow (A B : RelCompactBorelWindow E) : RelCompactBorelWindow E where
  carrier := A.carrier ∩ B.carrier
  measurableSet := A.measurableSet.inter B.measurableSet
  compactClosure := A.compactClosure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)

private def diffContinuityWindow (A B : RelCompactBorelWindow E) : RelCompactBorelWindow E where
  carrier := A.carrier \ B.carrier
  measurableSet := A.measurableSet.diff B.measurableSet
  compactClosure := A.compactClosure.of_isClosed_subset isClosed_closure
    (closure_mono sdiff_subset)

/-- Successive actual intersections and differences of relatively compact Borel windows. -/
private def continuityWindowLevel (S : Set (RelCompactBorelWindow E)) :
    ℕ → Set (RelCompactBorelWindow E)
  | 0 => insert emptyContinuityWindow S
  | n + 1 => continuityWindowLevel S n ∪
      (Set.image2 interContinuityWindow (continuityWindowLevel S n) (continuityWindowLevel S n) ∪
      Set.image2 diffContinuityWindow (continuityWindowLevel S n) (continuityWindowLevel S n))

private def continuityWindowClosure (S : Set (RelCompactBorelWindow E)) :
    Set (RelCompactBorelWindow E) := ⋃ n, continuityWindowLevel S n

private lemma continuityWindowLevel_monotone (S : Set (RelCompactBorelWindow E)) :
    Monotone (continuityWindowLevel S) := by
  apply monotone_nat_of_le_succ
  intro n A hA
  exact Or.inl hA

private lemma continuityWindowClosure_countable {S : Set (RelCompactBorelWindow E)}
    (hS : S.Countable) : (continuityWindowClosure S).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hS.insert _
  | succ n ih => exact ih.union ((ih.image2 ih _).union (ih.image2 ih _))

private lemma subset_continuityWindowClosure (S : Set (RelCompactBorelWindow E)) :
    S ⊆ continuityWindowClosure S := by
  intro A hA
  exact Set.mem_iUnion.mpr ⟨0, Or.inr hA⟩

private lemma empty_mem_continuityWindowClosure (S : Set (RelCompactBorelWindow E)) :
    emptyContinuityWindow ∈ continuityWindowClosure S := by
  exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩

private lemma inter_mem_continuityWindowClosure {S : Set (RelCompactBorelWindow E)}
    {A B : RelCompactBorelWindow E} (hA : A ∈ continuityWindowClosure S)
    (hB : B ∈ continuityWindowClosure S) :
    interContinuityWindow A B ∈ continuityWindowClosure S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
  have hn' := continuityWindowLevel_monotone S (Nat.le_max_left n m) hn
  have hm' := continuityWindowLevel_monotone S (Nat.le_max_right n m) hm
  exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inr (Or.inl ⟨A, hn', B, hm', rfl⟩)⟩

private lemma diff_mem_continuityWindowClosure {S : Set (RelCompactBorelWindow E)}
    {A B : RelCompactBorelWindow E} (hA : A ∈ continuityWindowClosure S)
    (hB : B ∈ continuityWindowClosure S) :
    diffContinuityWindow A B ∈ continuityWindowClosure S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
  have hn' := continuityWindowLevel_monotone S (Nat.le_max_left n m) hn
  have hm' := continuityWindowLevel_monotone S (Nat.le_max_right n m) hm
  exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inr (Or.inr ⟨A, hn', B, hm', rfl⟩)⟩

private lemma continuityWindowClosure_null_frontier (ν : Measure E)
    {S : Set (RelCompactBorelWindow E)} (hS : ∀ A ∈ S, ν (frontier A.carrier) = 0) :
    ∀ A ∈ continuityWindowClosure S, ν (frontier A.carrier) = 0 := by
  intro A hA
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
  clear hA
  induction n generalizing A with
  | zero =>
      rcases hn with rfl | hn
      · simp [emptyContinuityWindow]
      · exact hS A hn
  | succ n ih =>
      rcases hn with hn | hi | hd
      · exact ih _ hn
      · obtain ⟨B, hB, C, hC, rfl⟩ := hi
        exact null_frontier_inter (ih _ hB) (ih _ hC)
      · obtain ⟨B, hB, C, hC, rfl⟩ := hd
        change ν (frontier (B.carrier ∩ C.carrierᶜ)) = 0
        exact null_frontier_inter (ih _ hB) (by simpa only [frontier_compl] using ih _ hC)

end WindowClosure

section Existence
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Every s-finite Borel measure on a locally compact second-countable
Hausdorff space has an actual countable relatively compact continuity semiring. -/
theorem continuityWindowBasis_exists (ν : Measure E) [SFinite ν] :
    ∃ R : Set (RelCompactBorelWindow E), ContinuityWindowBasis E ν R := by
  obtain ⟨S, hSc, hSb, hS⟩ := exists_countable_null_frontier_precompact_basis ν
  let : Countable S := hSc.to_subtype
  let b : S → RelCompactBorelWindow E := fun U =>
    ⟨U.val, (hS U.val U.property).1.measurableSet, (hS U.val U.property).2.1⟩
  let R := continuityWindowClosure (Set.range b)
  refine ⟨R, ?_⟩
  refine {
    countable := continuityWindowClosure_countable (Set.countable_range b)
    empty_mem := ⟨emptyContinuityWindow, empty_mem_continuityWindowClosure _, rfl⟩
    intersection := ?_
    difference := ?_
    continuity := ?_
    localApproximation := ?_
  }
  · intro A hA B hB
    exact ⟨interContinuityWindow A B, inter_mem_continuityWindowClosure hA hB, rfl⟩
  · intro A hA B hB
    refine ⟨{diffContinuityWindow A B}, ?_, ?_, ?_⟩
    · intro C hC
      obtain rfl := Finset.mem_singleton.mp hC
      exact diff_mem_continuityWindowClosure hA hB
    · intro C hC D hD hCD
      exact (hCD ((Finset.mem_singleton.mp hC).trans (Finset.mem_singleton.mp hD).symm)).elim
    · simp [diffContinuityWindow]
  · apply continuityWindowClosure_null_frontier
    intro A hA
    obtain ⟨U, rfl⟩ := hA
    exact (hS U.val U.property).2.2
  · intro K U hK hU hKU
    have hex : ∀ x : K, ∃ V : S, x.val ∈ V.val ∧ V.val ⊆ U := by
      intro x
      obtain ⟨V, hVS, hxV, hVU⟩ := hSb.exists_subset_of_mem_open (hKU x.property) hU
      exact ⟨⟨V, hVS⟩, hxV, hVU⟩
    choose V hxV hVU using hex
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => (V x).val)
      (fun x => (hS (V x).val (V x).property).1)
      (by intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    have he : (⋃ B ∈ t.image (fun x => b (V x)), B.carrier) =
        ⋃ x ∈ t, (V x).val := by
      ext x
      simp [b]
    have ho : IsOpen (⋃ x ∈ t, (V x).val) :=
      isOpen_biUnion (fun x _ => (hS (V x).val (V x).property).1)
    refine ⟨t.image (fun x => b (V x)), ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
      exact subset_continuityWindowClosure _ ⟨V x, rfl⟩
    · rw [he, ho.interior_eq]
      exact ht
    · rw [he]
      exact iUnion₂_subset (fun x _ => hVU x)

end Existence
end WP.Probability

