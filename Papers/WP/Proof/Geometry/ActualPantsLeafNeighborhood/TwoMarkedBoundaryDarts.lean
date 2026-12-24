import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles

/-! The canonical subdivision of an actual two-dart boundary walk may
start at either original dart, with the other necessarily second. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LeafNeighborhood

open Set Function WP.Critical.ShortConfiguration

open Classical in
/-- Read the two actual darts of the boundary walk in its canonical
cycle parameter, with exactly the two possible cyclic origins. -/
theorem actual_two_marked_boundary_darts_canonical_order
    {X : Type*} [MetricSpace X] (N : EmbeddedNetwork.{_, 0} X) (R : NetworkRotation N)
    (c : R.BoundaryCycle N) (d e : NetworkDart N) (hne : d ≠ e)
    (hD : R.cycleDarts N c = {d,e}) :
    ∃ hSize : (R.cycleDarts N c).card = 2,
      let a := (cycleDartEquiv N R c ⟨0,by omega⟩).val
      let b := (cycleDartEquiv N R c ⟨1,by omega⟩).val
      (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  have hSize : (R.cycleDarts N c).card = 2 := by
    rw [hD]
    exact Finset.card_pair hne
  refine ⟨hSize,?_⟩
  let j₀ : Fin (R.cycleDarts N c).card := ⟨0,by omega⟩
  let j₁ : Fin (R.cycleDarts N c).card := ⟨1,by omega⟩
  let a := (cycleDartEquiv N R c j₀).val
  let b := (cycleDartEquiv N R c j₁).val
  change (a = d ∧ b = e) ∨ (a = e ∧ b = d)
  have hAB : a ≠ b := by
    intro h
    have hEq := (cycleDartEquiv N R c).injective (Subtype.ext h)
    exact Nat.zero_ne_one (congrArg Fin.val hEq)
  have hA : a ∈ ({d,e} : Finset (NetworkDart N)) :=
    hD ▸ (cycleDartEquiv N R c j₀).property
  have hB : b ∈ ({d,e} : Finset (NetworkDart N)) :=
    hD ▸ (cycleDartEquiv N R c j₁).property
  simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
  rcases hA with ha | ha
  · exact Or.inl ⟨ha,hB.resolve_left (fun hb => hAB (ha.trans hb.symm))⟩
  · exact Or.inr ⟨ha,hB.resolve_right (fun hb => hAB (ha.trans hb.symm))⟩

end WP.V5.Stage1.LeafNeighborhood
