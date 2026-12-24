import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Leaf rigidity for the finite tree of components and attachment points. -/

noncomputable section
set_option autoImplicit false

open SimpleGraph

namespace WP.AlgebraicGeometry

/-- An injective map of a finite tree fixing all leaves is the identity.
If a vertex moved it would keep two distinct neighbours after pruning each fixed leaf. -/
theorem tree_fix_of_moved {V : Type*} [Finite V] {G : SimpleGraph V} (h : G.IsTree)
    (f : V → V) (hf : Function.Injective f) (ha : ∀ x y, G.Adj x y → G.Adj (f x) (f y))
    (hm : ∀ x, f x ≠ x → ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z) :
    ∀ x, f x = x := by
  classical
  suffices ∀ n : ℕ, Nat.card V ≤ n → ∀ x, f x = x from this _ le_rfl
  intro n
  induction n generalizing V with
  | zero =>
    intro hn x
    let : Nonempty V := ⟨x⟩
    exact (Nat.not_lt_zero _ ((Nat.card_pos (α := V)).trans_le hn)).elim
  | succ n ih =>
    intro hn x
    by_cases hv : Subsingleton V
    · exact Subsingleton.elim _ _
    let : Nontrivial V := not_subsingleton_iff_nontrivial.mp hv
    let : Fintype V := Fintype.ofFinite _
    obtain ⟨v, hv⟩ := h.exists_vert_degree_one_of_nontrivial
    have hu := degree_eq_one_iff_existsUnique_adj.mp hv
    have hfix : f v = v := by
      by_contra hne
      obtain ⟨a, b, hab, hac, hn'⟩ := hm v hne
      exact hn' (hu.unique hab hac)
    by_cases hx : x = v
    · exact hx.symm ▸ hfix
    let S := ({v} : Set V)ᶜ
    let p : S → S := fun x => ⟨f x.val, fun e => x.property (hf (e.trans hfix.symm))⟩
    have hp : Function.Injective p := fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
    have ht : (G.induce S).IsTree :=
      ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce S⟩
    have hne (u : S) (he : p u ≠ u) : f u.val ≠ u.val := fun e => he (Subtype.ext e)
    have hadj (u : S) (he : p u ≠ u) (z : V) (hz : G.Adj u.val z) : z ∈ S := by
      intro e
      change z = v at e
      subst z
      have h' := ha _ _ hz.symm
      rw [hfix] at h'
      exact hne u he (hu.unique h' hz.symm)
    have hsm : Nat.card S < Nat.card V :=
      Finite.card_subtype_lt (p := fun x => x ∈ S) (x := v) (by simp [S])
    have hh (u : S) (he : p u ≠ u) :
        ∃ y z, (G.induce S).Adj u y ∧ (G.induce S).Adj u z ∧ y ≠ z := by
      obtain ⟨a, b, ha', hb', hab⟩ := hm u.val (hne u he)
      exact ⟨⟨a, hadj u he a ha'⟩, ⟨b, hadj u he b hb'⟩, ha', hb',
        fun h' => hab (congrArg Subtype.val h')⟩
    have hr := ih ht p hp (fun a b => ha a.val b.val) hh (by omega) ⟨x, hx⟩
    exact congrArg Subtype.val hr

end WP.AlgebraicGeometry
