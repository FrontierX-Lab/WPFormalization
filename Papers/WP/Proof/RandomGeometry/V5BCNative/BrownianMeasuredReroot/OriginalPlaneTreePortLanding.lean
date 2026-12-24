import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanMatch
import Batteries.Tactic.OpenPrivate

/-! First visits below a common starting corner form a descending boundary path. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open private CyclicLabelledContour.exists_walk_to_first_corner_at_level from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSuccessor

variable {V : Type} {c : CyclicLabelledContour V} {A i j : ℕ} {x y : ℤ}

def Landing (c : CyclicLabelledContour V) (A : ℕ) (x : ℤ) (i : ℕ) : Prop :=
  A ≤ i ∧ c.label (c.corner i) = x ∧ ∀ k, A ≤ k → k < i → x < c.label (c.corner k)

theorem landing_exists (hl : c.minimum ≤ x) (hh : x ≤ c.label (c.corner A)) :
    ∃ i, Landing c A x i := by
  rcases hh.eq_or_lt with he | he
  · exact ⟨A, le_rfl, he.symm, fun _ hk hi => (hi.not_ge hk).elim⟩
  obtain ⟨i, hi, hx, hv⟩ := c.exists_first_corner_at_level _ _ hl he
  exact ⟨i, hi.le, hx, hv⟩

theorem Landing.unique (h : Landing c A x i) (h' : Landing c A x j) : i = j := by
  rcases lt_trichotomy i j with he | he | he
  · exact ((h'.2.2 _ h.1 he).ne h.2.1.symm).elim
  · exact he
  · exact ((h.2.2 _ h'.1 he).ne h'.2.1.symm).elim

theorem Landing.down (h : Landing c A x i) (h' : Landing c A y j) (he : i ≤ j) :
    (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℤ) ≤ x - y := by
  obtain ⟨p, hp⟩ := CyclicLabelledContour.exists_walk_to_first_corner_at_level c i j he
    (fun _ hk hj => by rw [h'.2.1]; exact h'.2.2 _ (h.1.trans hk) hj)
  rw [h.2.1, h'.2.1] at hp
  have := c.successorGraph.dist_le p
  omega

theorem Landing.dist (h : Landing c A x i) (h' : Landing c A y j) :
    (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℤ) ≤ |x - y| := by
  rcases le_total i j with he | he
  · exact (h.down h' he).trans (le_abs_self _)
  rw [SimpleGraph.dist_comm, abs_sub_comm]
  exact (h'.down h he).trans (le_abs_self _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
