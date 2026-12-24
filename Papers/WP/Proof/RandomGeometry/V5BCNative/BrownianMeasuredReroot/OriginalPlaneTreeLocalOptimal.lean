import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepOptimal

/-! Minimize the defect count in the prescribed central block only. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry

variable {A : Type*} (G : Geometry A)
variable {n m : ℕ} {a : ℝ} {s t : A} {B : Finset ℕ}

def InteriorReaches (n m : ℕ) (a : ℝ) (s t : A) (B : Finset ℕ) : Prop :=
  ∀ p : G.Route n a s t, ∀ i, m ≤ i → i + m < n → i ∉ B →
    G.Contact n a p.val i ∨ G.Contact n a (back n p.val) (n - 1 - i)

theorem interior_optimal (ha : 0 < a) (p : G.Route n a s t)
    (hc : G.InteriorReaches n m a s t B) :
    ∃ x : G.Route n a s t, (restrict n m G.broken x).card ≤ (B.card + 1) * 3 := by
  classical
  let F := restrict n m (G.broken (n := n) (a := a) (s := s) (t := t))
  have h : ∃ l, ∃ x : G.Route n a s t, (F x).card = l := ⟨_, p, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  have hmin (y : G.Route n a s t) : (F x).card ≤ (F y).card := by
    rw [hx]
    exact Nat.find_min' h ⟨y, rfl⟩
  have hback (y : G.Route n a s t) (i : ℕ) (h : G.Contact n a (back n y.val) i) :
      Advance n (reverse n F) G.toLeft y i := by
    unfold F
    rw [restrict_reverse (fun y e he => ((G.broken_iff y e).mp he).1)]
    exact restrict_advance (G.backward ha h) _
  refine ⟨x, Sweep.interior_count (right := G.toRight) (left := G.toLeft)
    (n := n) (m := m) (fun _ _ he => (mem_filter.mp he).2) hmin ?_ ?_ ?_⟩
  · intro y i hi hi' hb
    exact (hc y i hi hi' hb).imp (fun h => restrict_advance (G.forward ha h) _) (hback y _)
  · intro y i hi hi' hb hy
    rcases hc y i hi hi' hb with h | h
    · exact restrict_advance (G.forward ha h) _
    · have hdrop := G.contact_drop ha (G.back_steps y.property.2.2) h
      unfold back at hdrop
      rw [show n + 1 - (n - 1 - i + 2) = i by omega,
        show n + 1 - (n - 1 - i + 1) = i + 1 by omega] at hdrop
      exact False.elim (lt_asymm hdrop hy)
  · intro y i hi hi' hb hy
    rcases hc y (n - 1 - i) (by omega) (by omega) hb with h | h
    · have hdrop := G.contact_drop ha y.property.2.2 h
      unfold toLeft back at hy
      rw [show n + 1 - (i + 1) = n - 1 - i + 1 by omega,
        show n + 1 - i = n - 1 - i + 2 by omega] at hy
      exact False.elim (lt_asymm hdrop hy)
    · rw [show n - 1 - (n - 1 - i) = i by omega] at h
      exact hback y _ h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry
