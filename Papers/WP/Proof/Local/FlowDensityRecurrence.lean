import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Data.Nat.Find

/-! Recurrence on orbits with infinitely many visits to one finite-measure set. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Function

namespace WP.V5.Local.ConformalWitness.Hopf

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X} {A F : Set X}

private theorem ae_wandering_visits (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) (hF : MeasurableSet F)
    (hw : ∀ x ∈ F, ∀ k : ℕ, 0 < k → (T : X → X)^[k] x ∉ F) :
    ∀ᵐ x ∂μ, x ∈ F → ∀ᶠ n : ℕ in atTop, (T : X → X)^[n] x ∉ A := by
  let E (n : ℕ) := A ∩ (T.symm : X → X)^[n] ⁻¹' F
  have hm (n : ℕ) : MeasurableSet (E n) :=
    hA.inter (hF.preimage (T.symm.measurable.iterate n))
  have hleft : LeftInverse (T.symm : X → X) T := T.symm_apply_apply
  have hright : LeftInverse (T : X → X) T.symm := T.apply_symm_apply
  have hd {i j : ℕ} (hij : i < j) : Disjoint (E i) (E j) := by
    refine Set.disjoint_left.mpr fun x hi hj => hw _ hj.2 (j - i) (by omega) ?_
    rw [show j = (j - i) + i from by omega, iterate_add_apply]
    rw [show j - i + i - i = j - i from by omega, hright.iterate]
    exact hi.2
  have dis : Pairwise (Disjoint on E) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim hd (fun h => (hd h).symm)
  let R (n : ℕ) := F ∩ (T : X → X)^[n] ⁻¹' A
  have hs : ∑' n, μ (R n) ≠ ⊤ := by
    have he (n : ℕ) : μ (R n) = μ (E n) := by
      rw [← (hT.iterate n).measure_preimage (hm n).nullMeasurableSet]
      congr 1
      ext x
      simp only [R, E, mem_inter_iff, mem_preimage]
      rw [hleft.iterate n x, and_comm]
    simp_rw [he]
    rw [← measure_iUnion dis hm]
    exact ne_top_of_le_ne_top hfin (measure_mono (iUnion_subset fun _ => inter_subset_left))
  filter_upwards [ae_eventually_notMem hs] with x hx hxF
  exact hx.mono fun _ hn h => hn ⟨hxF, h⟩

/-- Infinite forward visits to a fixed finite-measure set force recurrence in the
    starting set, even when the latter and the ambient space have infinite measure. -/
theorem ae_return_of_frequent (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) (hF : MeasurableSet F) :
    ∀ᵐ x ∂μ, x ∈ F → (∃ᶠ n : ℕ in atTop, (T : X → X)^[n] x ∈ A) →
      ∃ᶠ n : ℕ in atTop, (T : X → X)^[n] x ∈ F := by
  classical
  let W := {x ∈ F | ∀ k : ℕ, 0 < k → (T : X → X)^[k] x ∉ F}
  have hm : MeasurableSet W := by
    refine hF.inter ?_
    change MeasurableSet {x | ∀ k : ℕ, 0 < k → (T : X → X)^[k] x ∉ F}
    simp only [ofPred_forall, ← compl_ofPred]
    exact MeasurableSet.biInter (to_countable _) fun k _ =>
      (hF.preimage (hT.iterate k).measurable).compl
  have hp := ae_wandering_visits hT hA hfin hm (fun x hx k hk hy => hx.2 k hk hy.1)
  have hi : ∀ᵐ x ∂μ, ∀ k : ℕ, (T : X → X)^[k] x ∈ W →
      ∀ᶠ n : ℕ in atTop, (T : X → X)^[n] ((T : X → X)^[k] x) ∉ A :=
    ae_all_iff.mpr fun k => (hT.iterate k).quasiMeasurePreserving.ae hp
  filter_upwards [hi] with x hx hxF hax
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.mp h)
  let P (i : ℕ) := (T : X → X)^[i] x ∈ F
  let k := Nat.findGreatest P N
  have hw : (T : X → X)^[k] x ∈ W := by
    constructor
    · change P k
      by_cases hk : k = 0
      · rw [hk]
        exact hxF
      exact Nat.findGreatest_of_ne_zero rfl hk
    intro m hm
    rw [← iterate_add_apply]
    rcases le_or_gt N (m + k) with hle | hlt
    · exact hN _ hle
    exact Nat.findGreatest_is_greatest (P := P) (show k < m + k by omega) hlt.le
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hx k hw)
  obtain ⟨n, hn, hnA⟩ := frequently_atTop.1 hax (M + k)
  apply hM (n - k) (by omega)
  rwa [← iterate_add_apply, Nat.sub_add_cancel (show k ≤ n by omega)]

end WP.V5.Local.ConformalWitness.Hopf
