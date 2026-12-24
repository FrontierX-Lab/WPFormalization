import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldSlot

/-! Read the ordered list of completed side-tree barriers in the ambient
contour. Inner barriers precede outer barriers in contour order. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {A E a b K R : ℕ}
variable {D x : ℤ} {ps : List ℤ} {t : Forest}

def Arrayed (c : CyclicLabelledContour V) (E a b R : ℕ) (ps : List ℤ) (A B : ℕ) : Prop :=
  ∃ l r : ℕ → ℕ,
    (∀ i (hi : i < ps.length), A ≤ l i ∧ l i < r i ∧ r i ≤ B ∧
      Shield c E a b (l i) (r i) (ps[i] - 2 * R) ps[i] R ∧
        ∃ j, l i ≤ j ∧ j ≤ r i ∧ c.label (c.corner j) < ps[i] - 2 * R) ∧
    (∀ i j, i < j → j < ps.length → r j ≤ l i)

theorem Arrayed.mono {B L M : ℕ} (h : Arrayed c E a b R ps A B) (hl : L ≤ A) (hm : B ≤ M) :
    Arrayed c E a b R ps L M := by
  obtain ⟨l, r, hp, hj⟩ := h
  refine ⟨l, r, ?_, hj⟩
  intro i hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp i hi
  exact ⟨hl.trans h₁, h₂, h₃.trans hm, h₄⟩

theorem Arrayed.cons {p : ℤ} {B L M : ℕ} (h : Arrayed c E a b R ps A B)
    (hl : A ≤ L) (hr : L < M) (hb : B ≤ L)
    (hs : Shield c E a b L M (p - 2 * R) p R ∧
      ∃ j, L ≤ j ∧ j ≤ M ∧ c.label (c.corner j) < p - 2 * R) :
     Arrayed c E a b R (p :: ps) A M := by
  obtain ⟨l, r, hp, hj⟩ := h
  let l' : ℕ → ℕ := fun i => Nat.casesOn i L l
  let r' : ℕ → ℕ := fun i => Nat.casesOn i M r
  refine ⟨l', r', ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨hl, hr, le_rfl, hs⟩
    | succ i =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hp i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨h₁, h₂, h₃.trans (hb.trans hr.le), h₄⟩
  · intro i j hij hjs
    cases j with
    | zero => omega
    | succ j =>
      have h₀ := Nat.lt_of_succ_lt_succ hjs
      cases i with
      | zero => exact (hp j h₀).2.2.1.trans hb
      | succ i => exact hj i j (Nat.lt_of_succ_lt_succ hij) h₀

theorem Chain.arrayed (h : Chain K R D ps x t) (hp : ∀ p ∈ ps, legal K R p)
    (hb : b ≤ E) (ht : Region c a b (band K R) A t x) :
    Arrayed c E a b R ps A (A + 2 * t.numNodes) := by
  induction h generalizing A with
  | base h => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | @idle p x ps l t r i hx hl hr h ih =>
    have hx' : band K R < x := by omega
    obtain ⟨hi, _⟩ := ht.graft hx'
    refine (ih hp hi).mono (by omega) ?_
    rw [graft_size]
    omega
  | @step p x ps l t r i hx hl hr h ih =>
    have hx' : band K R < x := by omega
    obtain ⟨hi, hu⟩ := ht.graft hx'
    have hs := hu.shield hb hx' (hp p (by simp)) hr
    have hv := ih (fun v hv => hp v (by simp [hv])) hi
    have hn := hr.1
    have h₁ := hv.cons (by omega) (by omega) (by omega) hs
    refine h₁.mono (by omega) ?_
    rw [graft_size]
    omega

theorem chain_shields (h : Chain K R D ps x t) (hp : ∀ p ∈ ps, legal K R p)
    (hb : a + 2 * t.numNodes ≤ E) (ht : Tracks c a (sites t x)) :
    ∃ l r : ℕ → ℕ,
      (∀ i (hi : i < ps.length), a ≤ l i ∧ l i < r i ∧ r i ≤ a + 2 * t.numNodes ∧
        Shield c E a (a + 2 * t.numNodes) (l i) (r i) (ps[i] - 2 * R) ps[i] R ∧
        ∃ j, l i ≤ j ∧ j ≤ r i ∧ c.label (c.corner j) < ps[i] - 2 * R) ∧
      (∀ i j, i < j → j < ps.length → r j ≤ l i) :=
  h.arrayed hp hb (ht.region _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
