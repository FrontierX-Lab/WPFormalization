import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenSpine
import Mathlib.Probability.ProductMeasure

/-! The entire actual projected black spine has the independent original
decorated Kesten law. Its coordinates use the original complete tree
process and every actual finite side branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common RootCone SourceTail FixedCutProduct

/-- Read the full original marked root and finite side decoration at the
specified original black-spine position. -/
def originalBlackKestenSpineAt : ℕ → Trajectory → OriginalBlackKestenDecoration
  | 0, ω => (originalBlackKestenStep ω).1
  | n+1, ω => originalBlackKestenSpineAt n (originalBlackKestenStep ω).2

theorem measurable_originalBlackKestenSpineAt (n : ℕ) :
    Measurable (originalBlackKestenSpineAt n) := by
  induction n with
  | zero => exact measurable_originalBlackKestenStep.fst
  | succ n ih => exact ih.comp measurable_originalBlackKestenStep.snd

/-- The full actual projected sequence of original black-spine decorations. -/
def originalBlackKestenSpineReadout (ω : Trajectory) : ℕ → OriginalBlackKestenDecoration :=
  fun n => originalBlackKestenSpineAt n ω

theorem measurable_originalBlackKestenSpineReadout :
    Measurable originalBlackKestenSpineReadout :=
  Measurable.of_eval measurable_originalBlackKestenSpineAt

private def originalBlackKestenPrefixAt :
    (n : ℕ) → OriginalBlackKestenPrefix n → Fin n → OriginalBlackKestenDecoration
  | 0, _, i => Fin.elim0 i
  | n+1, q, i => Fin.cases q.1 (originalBlackKestenPrefixAt n q.2) i

private theorem measurable_originalBlackKestenPrefixAt (n : ℕ) (i : Fin n) :
    Measurable (fun q => originalBlackKestenPrefixAt n q i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (ih j).comp measurable_snd

private theorem originalBlackKestenPrefixAt_eq_originalSpine (n : ℕ) (ω : Trajectory) (i : Fin n) :
    originalBlackKestenPrefixAt n (originalBlackKestenPrefixReadout n ω).1 i =
      originalBlackKestenSpineReadout ω i.val := by
  induction n generalizing ω with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (originalBlackKestenStep ω).2 j

private theorem measurableSet_originalBlackKestenPrefix_box (n : ℕ)
    (B : Fin n → Set OriginalBlackKestenDecoration) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {q : OriginalBlackKestenPrefix n | ∀ i, originalBlackKestenPrefixAt n q i ∈ B i} := by
  have he : {q : OriginalBlackKestenPrefix n | ∀ i, originalBlackKestenPrefixAt n q i ∈ B i} =
      ⋂ i : Fin n, (fun q => originalBlackKestenPrefixAt n q i) ⁻¹' B i := by
    ext q
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurable_originalBlackKestenPrefixAt n i) (hB i)

private theorem originalBlackKestenPrefixMeasure_box (n : ℕ)
    (B : Fin n → Set OriginalBlackKestenDecoration) :
    originalBlackKestenPrefixMeasure n
      {q : OriginalBlackKestenPrefix n | ∀ i, originalBlackKestenPrefixAt n q i ∈ B i} =
        ∏ i, originalBlackKestenRootAndSides (B i) := by
  induction n with
  | zero =>
    have he : {q : OriginalBlackKestenPrefix 0 | ∀ i, originalBlackKestenPrefixAt 0 q i ∈ B i} = univ := by
      ext q
      simp
    rw [he]
    change (Measure.dirac ()) univ = _
    simp
  | succ n ih =>
    let prefixBoxProbability : IsProbabilityMeasure (originalBlackKestenPrefixMeasure n) :=
      originalBlackKestenPrefixMeasure_probability n
    let A : Set (OriginalBlackKestenPrefix n) := {q |
      ∀ i : Fin n, originalBlackKestenPrefixAt n q i ∈ B i.succ}
    have he : {q : OriginalBlackKestenPrefix (n+1) | ∀ i, originalBlackKestenPrefixAt (n+1) q i ∈ B i} =
        B 0 ×ˢ A := by
      ext q
      rcases q with ⟨u,v⟩
      simp only [Set.mem_ofPred_eq,Fin.forall_fin_succ,A]
      rfl
    rw [he]
    change (originalBlackKestenRootAndSides.prod (originalBlackKestenPrefixMeasure n)) (B 0 ×ˢ A) = _
    rw [Measure.prod_prod,Fin.prod_univ_succ]
    exact congrArg (originalBlackKestenRootAndSides (B 0) * ·) (ih (fun i => B i.succ))

private theorem originalBlackKestenSpine_cylinder_padding (s : Finset ℕ)
    (t : ℕ → Set OriginalBlackKestenDecoration) (n : ℕ)
    (hN : ∀ i ∈ s, i < n) :
    (∏ i : Fin n, originalBlackKestenRootAndSides (if i.val ∈ s then t i.val else univ)) =
      ∏ i ∈ s, originalBlackKestenRootAndSides (t i) := by
  classical
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let sf := Finset.univ.filter fun i : Fin n => i.val ∈ s
  let hp : IsProbabilityMeasure originalBlackKestenRootAndSides := originalBlackKestenRootAndSides_probability
  have hMap : sf.map e = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
      have hjs : j.val ∈ s := (Finset.mem_filter.mp hj).2
      exact he ▸ hjs
    · intro hi
      let j : Fin n := ⟨i,hN i hi⟩
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hi⟩,rfl⟩
  calc
    (∏ i : Fin n, originalBlackKestenRootAndSides (if i.val ∈ s then t i.val else univ)) =
        ∏ i ∈ sf, originalBlackKestenRootAndSides (t i.val) := by
      dsimp only [sf]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i.val ∈ s <;> simp [hi]
    _ = ∏ i ∈ sf.map e, originalBlackKestenRootAndSides (t i) :=
        (Finset.prod_map sf e (fun i => originalBlackKestenRootAndSides (t i))).symm
    _ = _ := by rw [hMap]

/-- The entire original half-type spine, projected to the actual successive
marked roots and complete finite side forests, has the countable product
of the native decorated black Kesten law. -/
theorem sourceTrajectoryLaw_map_originalBlackKestenSpineReadout (S : SourceFamily) :
    (sourceTrajectoryLaw halfType (S halfType)).map originalBlackKestenSpineReadout =
      Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides) := by
  classical
  let hK : IsProbabilityMeasure originalBlackKestenRootAndSides := originalBlackKestenRootAndSides_probability
  let ν := sourceTrajectoryLaw halfType (S halfType)
  let hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup id + 1
  have hN : ∀ i ∈ s, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let B (i : Fin n) := if i.val ∈ s then t i.val else univ
  have hB (i : Fin n) : MeasurableSet (B i) := by
    dsimp only [B]
    split_ifs
    · exact ht _
    · exact MeasurableSet.univ
  let P : Set (OriginalBlackKestenPrefix n) := {q |
    ∀ i, originalBlackKestenPrefixAt n q i ∈ B i}
  have hP : MeasurableSet P := measurableSet_originalBlackKestenPrefix_box n B hB
  have hPre : originalBlackKestenSpineReadout ⁻¹' (Set.pi (s : Set ℕ) t) =
      originalBlackKestenPrefixReadout n ⁻¹' (P ×ˢ (univ : Set Trajectory)) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Set.mem_univ,and_true,P,Set.mem_ofPred_eq,
      originalBlackKestenPrefixAt_eq_originalSpine]
    constructor
    · intro h i
      by_cases hi : i.val ∈ s
      · simpa [B,hi] using h i.val hi
      · simp [B,hi]
    · intro h i hi
      let j : Fin n := ⟨i,hN i hi⟩
      have hj := h j
      change originalBlackKestenSpineReadout ω i ∈ (if i ∈ s then t i else univ) at hj
      have hi' : i ∈ s := hi
      rw [ite_eq_left hi'] at hj
      exact hj
  have hBox : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_originalBlackKestenSpineReadout hBox,hPre,
    ← Measure.map_apply (measurable_originalBlackKestenPrefixReadout n) (hP.prod MeasurableSet.univ),
    sourceTrajectoryLaw_map_originalBlackKestenPrefixReadout,Measure.prod_prod,measure_univ,mul_one,
    originalBlackKestenPrefixMeasure_box]
  exact originalBlackKestenSpine_cylinder_padding s t n hN

/-- Black-root identification for any realization of the original native
half-type infinite trajectory. The right side records the entire
decorated projection, including every complete finite side branch. -/
theorem original_halfType_blackKesten_identification (T : ClassicalSpineSource halfType) :
    (sourceTrajectoryLaw halfType T).map originalBlackKestenSpineReadout =
      Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides) := by
  classical
  let S : SourceFamily := fun θ =>
    if h : θ = halfType then h.symm ▸ T else Classical.choice (classical_spine_source_exists θ)
  have hS : S halfType = T := by simp [S]
  simpa only [hS] using sourceTrajectoryLaw_map_originalBlackKestenSpineReadout S

end WP.V5.Brownian.BC.OrdinaryOffspring
