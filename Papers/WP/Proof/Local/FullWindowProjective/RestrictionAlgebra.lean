import Papers.WP.Proof.Local.FullWindowSupport.Coherence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport

theorem restrictConfiguration_comp_of_subset {s t : Set PSL2} (hst : s ⊆ t)
    (q : Configuration PSL2) : restrictConfiguration s (restrictConfiguration t q)=restrictConfiguration s q := by
  classical
  have he : (restrictConfiguration s (restrictConfiguration t q)).atoms=
      (restrictConfiguration s q).atoms := by
    apply Finset.ext
    intro a
    change (a ∈ (q.atoms.filter (· ∈ t)).filter (· ∈ s)) ↔ a ∈ q.atoms.filter (· ∈ s)
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hst h.2⟩,h.2⟩⟩
  exact congrArg Configuration.mk he

theorem integer_window_subset {n m : ℕ} (hnm : n ≤ m) : window (n : ℝ) ⊆ window (m : ℝ) := by
  intro a ha
  change displacement a ≤ (m : ℝ)
  exact (show displacement a ≤ (n : ℝ) from ha).trans (by exact_mod_cast hnm)

theorem integer_restriction_absorbs {n m : ℕ} (hnm : n ≤ m) (q : Configuration PSL2) :
    restrictConfiguration (window (n : ℝ)) (restrictConfiguration (window (m : ℝ)) q)=
      restrictConfiguration (window (n : ℝ)) q :=
  restrictConfiguration_comp_of_subset (integer_window_subset hnm) q

theorem finiteRestriction_after_integer (I : Finset ℕ) (n : ℕ) (hI : ∀ i ∈ I, i ≤ n) :
    finiteWindowRestriction I ∘ restrictConfiguration (window (n : ℝ)) = finiteWindowRestriction I := by
  funext q i
  exact integer_restriction_absorbs (hI i.val i.property) q

theorem coordinateRestriction_finiteRestriction {I J : Finset ℕ} (hJI : J ⊆ I) :
    Finset.restrict₂ (π := fun _ : ℕ => Configuration PSL2) hJI ∘ finiteWindowRestriction I = finiteWindowRestriction J := by
  funext q j
  rfl

theorem restriction_fixed_of_realizable {n : ℕ} {q : Configuration PSL2} (hq : RealizableAt n q) :
    restrictConfiguration (window (n : ℝ)) q=q := by
  obtain ⟨Γ,rfl⟩ := (realizableAt_iff_actual_window n q).mp hq
  exact (smaller_window_eq_restriction (actualWindows Γ) (le_refl n)).symm

end WP.V5.Local.WindowProjective
