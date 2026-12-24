import Papers.WP.Proof.Local.DeckPathBorel.Exists

/-! Finite actual deck-family quantification preserves joint Borel events,
by iterating the same Chabauty counting kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set MeasureTheory

namespace WP.V5.Local.DeckPathBorel

open WP.V5.Local WP.V5.Local.Representation

/-- Quantification over a finite tuple of the original group's elements
uses no measurable enumeration or unbounded analytic projection. -/
theorem measurableSet_exists_deckTuple (n : ℕ) {S : Type*} [MeasurableSpace S]
    (Γ : S → SurfaceGroup) (hΓ : Measurable Γ)
    (A : Set (S × (Fin n → PSL2))) (hA : MeasurableSet A) :
    MeasurableSet {s | ∃ a : Fin n → PSL2, (∀ i, a i ∈ (Γ s).val.group) ∧ (s, a) ∈ A} := by
  induction n generalizing S with
  | zero =>
    let a : Fin 0 → PSL2 := Fin.elim0
    have he : {s | ∃ b : Fin 0 → PSL2, (∀ i, b i ∈ (Γ s).val.group) ∧ (s, b) ∈ A} =
        (fun s => (s, a)) ⁻¹' A := by
      ext s
      constructor
      · rintro ⟨b, _, hb⟩
        have ha : b = a := funext fun i => Fin.elim0 i
        exact ha ▸ hb
      · intro hs
        exact ⟨a, fun i => Fin.elim0 i, hs⟩
    rw [he]
    exact hA.preimage (measurable_id.prodMk measurable_const)
  | succ n ih =>
    let Γ' (r : S × PSL2) := Γ r.1
    let f (r : (S × PSL2) × (Fin n → PSL2)) : S × (Fin (n + 1) → PSL2) := (r.1.1, Fin.cons r.1.2 r.2)
    have hf : Measurable f := by
      apply measurable_fst.fst.prodMk
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using measurable_fst.snd
      · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
    let B : Set ((S × PSL2) × (Fin n → PSL2)) := f ⁻¹' A
    have hB : MeasurableSet B := hA.preimage hf
    let E : Set (S × PSL2) := {r | ∃ b : Fin n → PSL2,
      (∀ i, b i ∈ (Γ' r).val.group) ∧ (r, b) ∈ B}
    have hE : MeasurableSet E := ih Γ' (hΓ.comp measurable_fst) B hB
    have h := measurableSet_exists_deck Γ hΓ E hE
    have he : {s | ∃ a : Fin (n + 1) → PSL2, (∀ i, a i ∈ (Γ s).val.group) ∧ (s, a) ∈ A}
        = {s | ∃ g : PSL2, g ∈ (Γ s).val.group ∧ (s, g) ∈ E} := by
      ext s
      constructor
      · rintro ⟨a, ha, hs⟩
        refine ⟨a 0, ha 0, Fin.tail a, fun j => ha j.succ, ?_⟩
        change (s, Fin.cons (a 0) (Fin.tail a)) ∈ A
        rwa [Fin.cons_self_tail]
      · rintro ⟨g, hg, b, hb, hB⟩
        exact ⟨Fin.cons g b, fun i => Fin.cases (by simpa only [Fin.cons_zero] using hg)
          (fun j => by simpa only [Fin.cons_succ] using hb j) i, hB⟩
    rw [he]
    exact h

end WP.V5.Local.DeckPathBorel
