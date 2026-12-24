import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFunction

/-! Actual disjoint point sets glue their local values to a single function.
No differentiability, weak-gradient or energy assertion is supplied as a field. -/

noncomputable section

open Set

namespace WP.V5.Stage1.FermiCollar

theorem disjoint_local_function_glue {I X : Type*} (S : I → Set X)
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) (u : I → X → ℂ) (fallback : X → ℂ) :
    ∃ v : X → ℂ, (∀ i x, x ∈ S i → v x = u i x) ∧
      (∀ x, (∀ i, x ∉ S i) → v x = fallback x) := by
  classical
  let v (x : X) : ℂ := if h : ∃ i, x ∈ S i then u (Classical.choose h) x else fallback x
  refine ⟨v, ?_, ?_⟩
  · intro i x hx
    have hex : ∃ j, x ∈ S j := ⟨i, hx⟩
    change (if h : ∃ j, x ∈ S j then u (Classical.choose h) x else fallback x) = u i x
    rw [dite_eq_left hex]
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hx
    rw [heq]
  · intro x hx
    have hn : ¬∃ i, x ∈ S i := fun ⟨i, hi⟩ => hx i hi
    exact dite_eq_right hn

end WP.V5.Stage1.FermiCollar
