import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCongruence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Two elementary surfaces determine any family with the measured cut recurrence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

variable {V W : Family}

theorem law_unique (v : Law V) (w : Law W)
    (tri : ∀ L : List ℝ, L.length = 3 → (∀ t ∈ L, 0 < t) → V 0 L = W 0 L)
    (tor : ∀ x : ℝ, 0 < x → V 1 [x] = W 1 [x]) (d : ℕ) :
    Agree V W d := by
  induction d with
  | zero =>
    intro g L hc
    omega
  | succ d ih =>
    intro g L hc hn hs hL
    by_cases hlt : WP.complexity g L.length < d
    · exact ih g L hlt hn hs hL
    cases L with
    | nil => exact (hn rfl).elim
    | cons x L =>
      rw [List.forall_mem_cons] at hL
      have hd : WP.complexity g (L.length + 1) = d := by
        rw [List.length_cons] at hc hlt
        omega
      by_cases h : 2 ≤ WP.complexity g (L.length + 1)
      · rw [v g x L h hL.1 hL.2,w g x L h hL.1 hL.2]
        exact step_congr (hd.symm ▸ ih) hL.2 x
      have hb : (g = 0 ∧ L.length = 2) ∨ (g = 1 ∧ L.length = 0) := by
        unfold WP.complexity at h
        unfold WP.Stable at hs
        rw [List.length_cons] at hs
        omega
      rcases hb with ⟨rfl,hl⟩|⟨rfl,hl⟩
      · exact tri _ (by simp [hl]) (List.forall_mem_cons.mpr hL)
      rw [List.length_eq_zero_iff.mp hl]
      exact tor x hL.1

theorem law_congr (v : Law V) (h : ∀ d, Agree V W d) : Law W := by
  intro g x L hc hx hp
  have hs : WP.Stable g (x :: L).length := by
    unfold WP.Stable
    unfold WP.complexity at hc
    rw [List.length_cons]
    omega
  rw [← h (WP.complexity g (x :: L).length + 1) g _ (Nat.lt_succ_self _)
    (List.cons_ne_nil _ _) hs (List.forall_mem_cons.mpr ⟨hx,hp⟩),v g x L hc hx hp]
  exact step_congr (h _) hp x

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
