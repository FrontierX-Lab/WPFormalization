import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAngularRotation

/-! The literal cyclic order of three marked rays determines the same
native angular rotation as the global sorted vertex chart. -/

noncomputable section
set_option autoImplicit false

open Set Function WP.Critical.ShortConfiguration

namespace WP.V5.Stage1.GeodesicNeighborhood

private theorem cyclic_order_three_commutes_rotate (e : Equiv.Perm (Fin 3))
    (h : (e 0 < e 1 ∧ e 1 < e 2) ∨ (e 1 < e 2 ∧ e 2 < e 0) ∨ (e 2 < e 0 ∧ e 0 < e 1)) :
    ∀ i, e (finRotate 3 i) = finRotate 3 (e i) := by
  have hRule : ∀ a b c : Fin 3,
      ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) →
        b = finRotate 3 a ∧ c = finRotate 3 b ∧ a = finRotate 3 c := by decide
  obtain ⟨h₀,h₁,h₂⟩ := hRule (e 0) (e 1) (e 2) h
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Three genuinely marked original outgoing darts in cyclic order give
exactly the written successor, independently of the argument branch. -/
theorem actual_three_dart_angular_successor {X : Type*} [MetricSpace X]
    (N : EmbeddedNetwork.{_,0} X) (angle : ∀ x : X, DartAt N x → ℝ)
    (h : ∀ x, Injective (angle x)) (x : X) (d : Fin 3 ≃ DartAt N x)
    (hCyclic : let a := angle x ∘ d
      (a 0 < a 1 ∧ a 1 < a 2) ∨ (a 1 < a 2 ∧ a 2 < a 0) ∨ (a 2 < a 0 ∧ a 0 < a 1)) :
    ∀ i, (networkAngularRotation N angle h).successor (d i).val =
      (d (finRotate 3 i)).val := by
  classical
  obtain ⟨n,e,hE,hNext⟩ := exists_sorted_angular_darts N angle h x
  have hn : n = 3 := by simpa only [Fintype.card_fin] using Fintype.card_congr (e.trans d.symm)
  subst n
  let f := d.trans e.symm
  have hF (i : Fin 3) : e (f i) = d i := e.apply_symm_apply _
  have hLess (i j : Fin 3) (hij : angle x (d i) < angle x (d j)) : f i < f j := by
    apply hE.lt_iff_lt.mp
    change angle x (e (f i)) < angle x (e (f j))
    simpa only [hF] using hij
  have hOrder : (f 0 < f 1 ∧ f 1 < f 2) ∨ (f 1 < f 2 ∧ f 2 < f 0) ∨ (f 2 < f 0 ∧ f 0 < f 1) := by
    rcases hCyclic with h | h | h
    · exact Or.inl ⟨hLess 0 1 h.1,hLess 1 2 h.2⟩
    · exact Or.inr (Or.inl ⟨hLess 1 2 h.1,hLess 2 0 h.2⟩)
    · exact Or.inr (Or.inr ⟨hLess 2 0 h.1,hLess 0 1 h.2⟩)
  intro i
  rw [←hF i,hNext,←cyclic_order_three_commutes_rotate f hOrder i,hF]

end WP.V5.Stage1.GeodesicNeighborhood
