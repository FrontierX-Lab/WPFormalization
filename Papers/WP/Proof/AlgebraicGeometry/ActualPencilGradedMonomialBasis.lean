import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedExact

/-! A degree-two verification suffices for a compatible homogeneous basis in every degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    {G : ℕ → Submodule K A} {s t : A} {ι : Type} {d : ι → ℕ}

def term (s t : A) (d : ι → ℕ) (v : ι → A) (n : ℕ) (r : Monomial d n) : A :=
  v r.val.1 * s ^ r.val.2 * t ^ (n - (d r.val.1 + r.val.2))

def terms (K : Type) [Field K] [Algebra K A] (s t : A) (d : ι → ℕ)
    (v : ι → A) (n : ℕ) : Submodule K A :=
  Submodule.span K (Set.range (term s t d v n))

theorem primitive_mem (v : ι → A) (i : ι) : v i ∈ terms K s t d v (d i) := by
  let r : Monomial d (d i) := Monomial.mk (i, 0) (by simp)
  exact Submodule.subset_span ⟨r, by simp [term, r]⟩

theorem step_mem {v : ι → A} {n : ℕ} {x : A} (h : x ∈ terms K s t d v n) :
    x * s ∈ terms K s t d v (n + 1) ∧ x * t ∈ terms K s t d v (n + 1) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    have hr := r.property
    constructor
    · let u : Monomial d (n + 1) := Monomial.mk (r.val.1, r.val.2 + 1) (by dsimp; omega)
      refine Submodule.subset_span ⟨u, ?_⟩
      simp only [term, u, Monomial.val_mk]
      rw [show n + 1 - (d r.val.1 + (r.val.2 + 1)) = n - (d r.val.1 + r.val.2) by omega,
        pow_succ, ← mul_assoc, mul_right_comm _ s]
    · let u : Monomial d (n + 1) := Monomial.mk r.val (by omega)
      refine Submodule.subset_span ⟨u, ?_⟩
      simp only [term, u, Monomial.val_mk]
      rw [show n + 1 - (d r.val.1 + r.val.2) = n - (d r.val.1 + r.val.2) + 1 by omega,
        pow_succ, ← mul_assoc]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul, add_mul]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul k x _ hx =>
    rw [smul_mul_assoc, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ k hx.1, Submodule.smul_mem _ k hx.2⟩

namespace ExactPencil

variable (P : ExactPencil K G s t)

include P

theorem term_mem (v : ι → A) (hv : ∀ i, v i ∈ G (d i)) (n : ℕ)
    (r : Monomial d n) : term s t d v n r ∈ G n := by
  have hmul (a : A) (ha : ∀ m, ∀ x ∈ G m, x * a ∈ G (m + 1))
      (m : ℕ) {x : A} (hx : x ∈ G m) (j : ℕ) : x * a ^ j ∈ G (m + j) := by
    induction j with
    | zero => simpa only [pow_zero, mul_one, Nat.add_zero] using hx
    | succ j ih => rw [pow_succ, ← mul_assoc]; exact ha _ _ ih
  have hx := hmul s P.mul_s _ (hv r.val.1) r.val.2
  have hy := hmul t P.mul_t _ hx (n - (d r.val.1 + r.val.2))
  rw [Nat.add_sub_of_le r.property] at hy
  exact hy

theorem span_of_low (v : ι → A) (h : ∀ n ≤ 2, G n ≤ terms K s t d v n) :
    ∀ n, G n ≤ terms K s t d v n := by
  intro n
  induction n with
  | zero => exact h _ (by decide)
  | succ n ih =>
    by_cases hn : n + 1 ≤ 2
    · exact h _ hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := P.recurrence m (by omega) w hw
    exact Submodule.add_mem _ (step_mem (ih hx)).1 (step_mem (ih hy)).2

theorem card_of_low [Fintype ι] (hd : ∀ i, d i ≤ 2)
    (h : ∀ n ≤ 2, Fintype.card (Monomial d n) = finrank K (G n)) :
    ∀ n, Fintype.card (Monomial d n) = finrank K (G n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact h _ hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hdim := P.rank_recurrence m (by omega)
    apply Nat.add_right_cancel (m := finrank K (G m))
    rw [hdim, ← ih m (by omega), ← ih (m + 1) (by omega)]
    simp only [Monomial.card, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hd i; omega

/-- Extend a primitive frame verified through degree two to all graded pieces. -/
def frame [Fintype ι] (o : ι) (v : ι → A) (ho : v o = 1)
    (hd₀ : d o = 0) (hu : ∀ i, d i = 0 → i = o) (hd : ∀ i, d i ≤ 2)
    (hv : ∀ i, v i ∈ G (d i)) (h : ∀ n ≤ 2, G n ≤ terms K s t d v n)
    (hc : ∀ n ≤ 2, Fintype.card (Monomial d n) = finrank K (G n)) :
    Frame K G s t d o := by
  let b (n : ℕ) (r : Monomial d n) : G n :=
    ⟨term s t d v n r, P.term_mem v hv n r⟩
  have hs (n : ℕ) : ⊤ ≤ Submodule.span K (Set.range (b n)) := by
    intro x _
    have hx := P.span_of_low v h n x.property
    change x.val ∈ Submodule.span K (Set.range (term s t d v n)) at hx
    rw [show term s t d v n = (G n).subtype ∘ b n from rfl, Set.range_comp,
      ← Submodule.map_span] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact (show y = x from Subtype.ext he) ▸ hy
  exact {
    v := v
    unit := ho
    degree_zero := hd₀
    zero_unique := hu
    degree := hd
    mem := hv
    basis := fun n => basisOfTopLeSpanOfCardEqFinrank (b n) (hs n) (P.card_of_low hd hc n)
    apply := fun n r => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]; rfl }

end ExactPencil

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
