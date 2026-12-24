import Papers.WP.Proof.Local.FullWindowSupport.Realizable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Topology MeasureTheory
namespace WP.V5.Local.WindowSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.BallBorel

/-- Restriction compatibility plus actual single-window realizability is a
COUNTABLE description of the original identity/inverse/product/torsion tests. -/
theorem finiteWindowRelations_iff_countable_support (W : WindowSequence) :
    FiniteWindowRelations W ↔
      (∀ n m : ℕ, n ≤ m → W n=restrictConfiguration (window (n : ℝ)) (W m)) ∧
      (∀ n : ℕ, RealizableAt n (W n)) := by
  constructor
  · intro h
    refine ⟨fun n m hnm => smaller_window_eq_restriction ⟨W,h⟩ hnm,?_⟩
    intro n
    apply (realizableAt_iff_actual_window n (W n)).mpr
    refine ⟨surfaceMap ⟨W,h⟩,?_⟩
    exact congrArg (fun V : ValidWindows => V.val n) (actual_windows_of_reconstructed ⟨W,h⟩)
  · rintro ⟨hr,hl⟩
    have actual (n : ℕ) : ∃ Γ : SurfaceGroup, actualFullWindow Γ n=W n :=
      (realizableAt_iff_actual_window n (W n)).mp (hl n)
    have smaller (Γ : SurfaceGroup) {n m : ℕ} (hnm : n ≤ m)
        (hm : actualFullWindow Γ m=W m) : actualFullWindow Γ n=W n := by
      calc
        _=restrictConfiguration (window (n : ℝ)) (actualFullWindow Γ m) :=
          smaller_window_eq_restriction (actualWindows Γ) hnm
        _=restrictConfiguration (window (n : ℝ)) (W m) := congrArg _ hm
        _=W n := (hr n m hnm).symm
    refine {restriction:=?_,one:=?_,inv:=?_,mul:=?_,noTorsion:=?_}
    · intro n m hnm a
      classical
      rw [hr n m hnm]
      change a ∈ (W m).atoms.filter (· ∈ window (n : ℝ)) ↔ _
      exact Finset.mem_filter
    · obtain ⟨Γ,hΓ⟩ := actual 0
      rw [←hΓ]
      exact (actual_full_window_relations Γ).one
    · intro n a ha
      obtain ⟨Γ,hΓ⟩ := actual n
      rw [←hΓ] at ha ⊢
      exact (actual_full_window_relations Γ).inv n a ha
    · intro n a b ha hb
      obtain ⟨Γ,hΓ⟩ := actual (2*n)
      have hn := smaller Γ (n := n) (m := 2*n) (by omega) hΓ
      rw [←hn] at ha hb
      rw [←hΓ]
      exact (actual_full_window_relations Γ).mul n a b ha hb
    · intro n a ha m hm hp
      obtain ⟨Γ,hΓ⟩ := actual n
      rw [←hΓ] at ha
      exact (actual_full_window_relations Γ).noTorsion n a ha m hm hp

theorem measurableSet_finiteWindowRelations :
    MeasurableSet {W : WindowSequence | FiniteWindowRelations W} := by
  have hr (n m : ℕ) : MeasurableSet {W : WindowSequence |
      n ≤ m → W n=restrictConfiguration (window (n : ℝ)) (W m)} := by
    by_cases hnm : n ≤ m
    · simp only [hnm,true_implies]
      exact measurableSet_configuration_eq (measurable_pi_apply n)
        ((measurable_restrictConfiguration _ (measurable_integer_window n)).comp (measurable_pi_apply m))
    · simp only [hnm,false_implies,ofPred_true]
      exact MeasurableSet.univ
  have he : {W : WindowSequence | FiniteWindowRelations W} =
      (⋂ n : ℕ, ⋂ m : ℕ, {W : WindowSequence |
        n ≤ m → W n=restrictConfiguration (window (n : ℝ)) (W m)}) ∩
      (⋂ n : ℕ, {W : WindowSequence | RealizableAt n (W n)}) := by
    ext W
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,finiteWindowRelations_iff_countable_support]
  rw [he]
  exact (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => hr n m).inter
    (MeasurableSet.iInter fun n => (measurableSet_realizableAt n).preimage (measurable_pi_apply n))

/-- The TRUE full-window map embeds actual surface-group states into the
original product sigma, with Borel image exactly the coherent window locus. -/
theorem measurableEmbedding_actual_full_sequence :
    MeasurableEmbedding (fun Γ : SurfaceGroup => (actualWindows Γ).val) :=
  (MeasurableEmbedding.subtype_coe measurableSet_finiteWindowRelations).comp
    fullWindowsMeasurableEquiv.measurableEmbedding

theorem range_actual_full_sequence :
    Set.range (fun Γ : SurfaceGroup => (actualWindows Γ).val) =
      {W : WindowSequence | FiniteWindowRelations W} := by
  ext W
  constructor
  · rintro ⟨Γ,rfl⟩
    exact (actualWindows Γ).property
  · intro h
    exact ⟨surfaceMap ⟨W,h⟩,congrArg Subtype.val (actual_windows_of_reconstructed ⟨W,h⟩)⟩

end WP.V5.Local.WindowSupport
