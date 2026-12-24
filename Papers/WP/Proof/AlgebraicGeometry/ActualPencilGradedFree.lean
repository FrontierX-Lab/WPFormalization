import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedMonomialBasis

/-! A free homogeneous basis of a section ring with an exact covering pencil.
The primitive generators have degrees zero, one, and two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

abbrev Primitive (m r : ℕ) := Option (Fin m ⊕ Fin r)

def weight (m r : ℕ) : Primitive m r → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

theorem card_weight (m r n : ℕ) :
    Fintype.card (Monomial (weight m r) n) = n + 1 + (m * n + r * (n - 1)) := by
  rw [Monomial.card, Fintype.sum_option, Fintype.sum_sum_type]
  simp [weight, Nat.succ_sub_succ_eq_sub]

namespace ExactPencil

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    {G : ℕ → Submodule K A} {s t : A} (P : ExactPencil K G s t)

private theorem next_span {ι : Type} (d : ι → ℕ) (v : ι → A) (n : ℕ)
    (C : Submodule K (G (n + 1))) (hC : IsCompl (P.pair n).range C)
    {J : Type} (b : Basis J K C)
    (h : G n ≤ terms K s t d v n)
    (hb : ∀ i, (b i).val.val ∈ terms K s t d v (n + 1)) :
    G (n + 1) ≤ terms K s t d v (n + 1) := by
  intro x hx
  have hx' : (⟨x, hx⟩ : G (n + 1)) ∈ (P.pair n).range ⊔ C := by
    rw [hC.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, ⟨⟨u, w⟩, hy⟩, z, hz, he⟩ := Submodule.mem_sup.mp hx'
  have hy' : y.val ∈ terms K s t d v (n + 1) := by
    rw [← hy]
    exact Submodule.add_mem _ (step_mem (h u.property)).1 (step_mem (h w.property)).2
  have hz' : z.val ∈ terms K s t d v (n + 1) := by
    let f := (G (n + 1)).subtype.comp C.subtype
    have hc : ⊤ ≤ (terms K s t d v (n + 1)).comap f := by
      rw [← b.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hb i
    exact hc (Submodule.mem_top : (⟨z, hz⟩ : C) ∈ ⊤)
  exact (show y.val + z.val = x from congrArg Subtype.val he) ▸
    Submodule.add_mem _ hy' hz'

include P in
/-- The two numbers of primitive generators are determined by the dimensions in
degrees one and two. The frame uses the original pair of sections throughout. -/
theorem exists_frame :
    ∃ m r : ℕ, finrank K (G 1) = 2 + m ∧ finrank K (G 2) = 3 + (m * 2 + r) ∧
      Nonempty (Frame K G s t (weight m r) none) := by
  let _ := P.finite 1
  let _ := P.finite 2
  obtain ⟨U, hU⟩ := (P.pair 0).range.exists_isCompl
  obtain ⟨W, hW⟩ := (P.pair 1).range.exists_isCompl
  let m := finrank K U
  let r := finrank K W
  have hr1 : finrank K (G 1) = 2 + m := by
    rw [← Submodule.finrank_add_eq_of_isCompl hU, P.rank_pair_zero]
  have hr2 : finrank K (G 2) = 3 + (m * 2 + r) := by
    have hp := P.rank_pair 0
    change finrank K (P.pair 1).range + finrank K (G 0) = finrank K (G 1) + finrank K (G 1) at hp
    rw [P.rank_zero, hr1] at hp
    rw [← Submodule.finrank_add_eq_of_isCompl hW]
    change finrank K (P.pair 1).range + r = _
    omega
  let b := finBasis K U
  let c := finBasis K W
  let v : Primitive m r → A
    | none => 1
    | some (.inl i) => (b i).val.val
    | some (.inr i) => (c i).val.val
  let d := weight m r
  have h0 : G 0 ≤ terms K s t d v 0 := by
    rw [P.zero, Submodule.span_singleton_le_iff_mem]
    exact primitive_mem (K := K) (s := s) (t := t) (d := d) v none
  have h1 : G 1 ≤ terms K s t d v 1 :=
    P.next_span d v 0 U hU b h0 fun i => primitive_mem (d := d) v (some (.inl i))
  have h2 : G 2 ≤ terms K s t d v 2 :=
    P.next_span d v 1 W hW c h1 fun i => primitive_mem (d := d) v (some (.inr i))
  refine ⟨m, r, hr1, hr2, ⟨P.frame none v rfl rfl ?_ ?_ ?_ ?_ ?_⟩⟩
  · rintro (_ | (i | i)) <;> simp [weight]
  · rintro (_ | (i | i)) <;> simp [weight]
  · rintro (_ | (i | i))
    · change (1 : A) ∈ G 0
      rw [P.zero]
      exact Submodule.subset_span (Set.mem_singleton _)
    · exact (b i).val.property
    · exact (c i).val.property
  · intro n hn
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · intro n hn
    rw [card_weight]
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · simp [P.rank_zero]
    · simp [hr1]
    · simp [hr2]

end ExactPencil

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
