import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepCeiling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordMass

/-! Keep the maximum possible entrance level throughout the descent.
The gap records how far the current vertex lies above that level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A N : ℕ} {s t : ℕ → ℕ} {x g cap : ℤ}
  {u l r : Forest} {i : Fin 3} {q : Site}

def DeepEnd (c : CyclicLabelledContour V) (E a b A : ℕ)
    (u : Forest) (x g : ℤ) (q : Site) : Prop :=
  0 ≤ g ∧ ∃ (cap : ℤ) (N : ℕ) (s t : ℕ → ℕ), cap < x - g ∧
    Region c a b cap A u x ∧ Travel c E a b cap N s t ∧
    Entry A u x (decide (0 < g)) (t 0) ∧ AtSite A u x (t N) q

theorem DeepEnd.endpoint (h : DeepEnd c E a b A u x g q) :
    Endpoint c E a b A u x (decide (0 < g)) q := by
  obtain ⟨hg, p, n, s, t, hp, hr, hs, he, ht⟩ := h
  exact ⟨p, n, s, t, by omega, hr, hs, he, ht⟩

theorem deep_left (hg : 0 ≤ g) (hp : cap < x - g)
    (hr : Region c a b cap A (.node i l r) x)
    (h : Travel c E a b cap N s t) (he : Entry A (.node i l r) x (decide (0 < g)) (t 0))
    (ht : AtSite (A + 1) l (offspring x i) (t N) q) :
    DeepEnd c E a b (A + 1) l (offspring x i) (childGap g i) q := by
  have hx : cap < x := by omega
  rcases lt_or_ge cap (offspring x i) with hy | hy
  · have h₁ := (hr.children hx).1
    have ht' : t N < A + 1 + 2 * l.numNodes + 1 := Nat.lt_succ_of_le ht.bounds.2
    have hv := he.before (h.before h₁.2.2.2.2 ht' (Nat.zero_le _))
    refine ⟨le_max_left _ _, cap, N, s, t, ?_, h₁, h, Or.inl (by omega), ht⟩
    unfold childGap
    unfold offspring at hy ⊢
    omega
  have hi : i = 0 := by unfold offspring at hy; omega
  have hz : childGap g i = 0 := by unfold childGap; unfold offspring at hy ⊢; omega
  have hv := left_endpoint hx hr h he ht
  rw [hz]
  refine ⟨le_rfl, ?_⟩
  simp only [sub_zero]
  rw [hi] at hv ⊢
  exact hv

theorem deep_right (hg : 0 ≤ g) (hp : cap < x - g)
    (hr : Region c a b cap A (.node i l r) x)
    (h : Travel c E a b cap N s t) (he : Entry A (.node i l r) x (decide (0 < g)) (t 0))
    (ht : AtSite (A + 1 + 2 * l.numNodes + 1) r x (t N) q) :
    openChild x g i l ∧ DeepEnd c E a b (A + 1 + 2 * l.numNodes + 1) r x g q := by
  obtain ⟨h₁, h₂⟩ := hr.children (by omega)
  have h₀ (hg' : 0 < g) : t 0 < A :=
    he.resolve_right fun hu => by simp [hg'] at hu
  refine ⟨?_, hg, cap, N, s, t, hp, h₂, h, ?_, ht⟩
  · intro hv htrap
    have hz : cap ≤ offspring x i - 4096 := by unfold offspring; omega
    have := h₀ (by omega)
    exact htrap hz h₁ h.1 h.2.1 h.2.2.1 (by omega) h.2.2.2 ht.bounds.1
  rcases hg.eq_or_lt with rfl | hg
  · exact he.sibling
  exact Or.inl (by have := h₀ hg; omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
