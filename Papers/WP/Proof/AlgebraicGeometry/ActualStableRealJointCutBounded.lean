import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCusp

/-! Cutting never raises genus; comparison can stop at a prescribed genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open Finset

open Leading

open MeasureTheory WP.V5.GenuineChildCut

variable {V W : Family} {G g : ℕ}

def BoundedLaw (G : ℕ) (V : Family) : Prop :=
  ∀ g x (L : List ℝ), g ≤ G → 2 ≤ WP.complexity g (L.length+1) → 0 < x →
    (∀ t ∈ L, 0 < t) → V g (x :: L) = step V g x L

theorem step_local (x : ℝ) (L : List ℝ) (h : ∀ k ≤ g, V k = W k) :
    step V g x L = step W g x L := by
  have he (k : ℕ) (hk : k ≤ g) : stable V k = stable W k := by
    funext T
    rw [stable,stable,h k hk]
  have hh (k : ℕ) (hk : k ≤ g) (p : ℕ → Bool) :
      splitTerm V g k p x L = splitTerm W g k p x L := by
    simp only [splitTerm,he k hk,he (g-k) (Nat.sub_le _ _)]
  simp only [step,edgeTerm,handleTerm,he g le_rfl,he (g-1) (Nat.sub_le _ _)]
  congr 3
  refine sum_congr rfl fun k hk => sum_congr rfl fun I _ => ?_
  exact hh k (mem_range_succ_iff.mp hk) _

theorem step_bounded (x : ℝ) (L : List ℝ) (hg : g ≤ G)
    (hp : ∀ t ∈ L, 0 < t)
    (h : ∀ k (M : List ℝ), k ≤ G →
      WP.complexity k M.length < WP.complexity g (L.length + 1) →
      M ≠ [] → WP.Stable k M.length → (∀ t ∈ M, 0 < t) → V k M = W k M) :
    step V g x L = step W g x L := by
  let U : Family := fun k => if k ≤ G then W k else V k
  have ha : Agree V U (WP.complexity g (L.length + 1)) := by
    intro k M hc hn hs ht
    by_cases hk : k ≤ G
    · rw [show U k = W k from ite_eq_left hk]
      exact h k M hk hc hn hs ht
    rw [show U k = V k from ite_eq_right hk]
  exact (step_congr ha hp x).trans (step_local x L fun k hk => ite_eq_left (hk.trans hg))

theorem law_unique_bounded (v : BoundedLaw G V) (w : BoundedLaw G W)
    (tri : ∀ L : List ℝ, L.length = 3 → (∀ t ∈ L, 0 < t) → V 0 L = W 0 L)
    (tor : ∀ x : ℝ, 0 < x → V 1 [x] = W 1 [x]) (d : ℕ) :
    ∀ g (L : List ℝ), g ≤ G → WP.complexity g L.length < d →
      L ≠ [] → WP.Stable g L.length → (∀ t ∈ L, 0 < t) → V g L = W g L := by
  induction d with
  | zero =>
    intro g L _ hc
    omega
  | succ d ih =>
    intro g L hg hc hn hs hL
    by_cases hlt : WP.complexity g L.length < d
    · exact ih g L hg hlt hn hs hL
    cases L with
    | nil => exact (hn rfl).elim
    | cons x L =>
      rw [List.forall_mem_cons] at hL
      have hd : WP.complexity g (L.length + 1) = d := by
        rw [List.length_cons] at hc hlt
        omega
      by_cases h : 2 ≤ WP.complexity g (L.length + 1)
      · rw [v g x L hg h hL.1 hL.2,w g x L hg h hL.1 hL.2]
        apply step_bounded x L hg hL.2
        rw [hd]
        exact ih
      have hb : (g = 0 ∧ L.length = 2) ∨ (g = 1 ∧ L.length = 0) := by
        unfold WP.complexity at h
        unfold WP.Stable at hs
        rw [List.length_cons] at hs
        omega
      rcases hb with ⟨rfl,hl⟩|⟨rfl,hl⟩
      · exact tri _ (by simp [hl]) (List.forall_mem_cons.mpr hL)
      rw [List.length_eq_zero_iff.mp hl]
      exact tor x hL.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
