import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalLaw

/-! Count the uncovered edges of a line using the strictly descending
directions chosen at its interior vertices. No edge can be chosen twice. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

def clamp (l N i : ℕ) : ℕ := min (max l i) (N - l)

section
variable {V : Type} (D : V → V → ℕ) (q : V) (B : ℕ)

def drops (x y : V) : Prop :=
  D y q < D x q ∧ D x y + D y q ≤ D x q + B

variable (u : ℕ → V)

def coveredAt (i : ℕ) : Prop :=
  drops D q B (u (i + 1)) (u i) ∨ drops D q B (u (i + 1)) (u (i + 2))

def coveredEdge (i : ℕ) : Prop :=
  drops D q B (u i) (u (i + 1)) ∨ drops D q B (u (i + 1)) (u i)

open _root_.Classical in
def exceptions (l N : ℕ) : Finset ℕ :=
  (Finset.Ico l (N - l)).filter fun i => ¬coveredAt D q B u i

open _root_.Classical in
private theorem oriented_card (l N : ℕ) :
    ((Finset.Ico l (N - l)).filter (coveredAt D q B u)).card ≤
      ((Finset.Icc l (N - l)).filter (coveredEdge D q B u)).card := by
  let F := fun i => if drops D q B (u (i + 1)) (u i) then i else i + 1
  apply Finset.card_le_card_of_injOn F
  · intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_Ico] at hi
    apply Finset.mem_filter.mpr
    unfold F
    split
    · next h₁ => exact ⟨Finset.mem_Icc.mpr (by omega), Or.inr h₁⟩
    · next h₁ => exact ⟨Finset.mem_Icc.mpr (by omega), Or.inl (h.resolve_left h₁)⟩
  · intro i hi r hr he
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hr).2
    unfold F at he
    split at he <;> split at he
    · exact he
    · next h₃ h₄ =>
      subst i
      exact ((h₂.resolve_left h₄).1.not_ge h₃.1.le).elim
    · next h₃ h₄ =>
      subst r
      exact ((h₁.resolve_left h₃).1.not_ge h₄.1.le).elim
    · omega

open _root_.Classical in
theorem clamped_cover (l N : ℕ) :
    ∃ bad : Finset ℕ, bad.card ≤ (exceptions D q B u l N).card + 1 ∧
      ∀ i : ℕ, i ∉ bad → clamp l N i = clamp l N (i + 1) ∨ coveredEdge D q B u i := by
  let F := Finset.Ico l (N - l)
  let G := Finset.Icc l (N - l)
  refine ⟨G.filter (fun i => ¬coveredEdge D q B u i), ?_, ?_⟩
  · have h₁ := Finset.card_filter_add_card_filter_not (s := F) (coveredAt D q B u)
    have h₂ := Finset.card_filter_add_card_filter_not (s := G) (coveredEdge D q B u)
    have h₃ : G.card ≤ F.card + 1 := by
      rw [show G = Finset.Icc l (N - l) from rfl, show F = Finset.Ico l (N - l) from rfl,
        Nat.card_Icc, Nat.card_Ico]
      omega
    have h₄ := oriented_card D q B u l N
    unfold exceptions
    unfold F G at *
    omega
  · intro i hi
    by_cases he : clamp l N i = clamp l N (i + 1)
    · exact Or.inl he
    right
    by_contra h
    apply hi
    unfold clamp at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h⟩

end
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
