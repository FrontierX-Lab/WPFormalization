import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassGraft

/-! If the protected chain cannot block a crossing, a low ancestor has corners on both sides. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {A B E K R G : ℕ}
    {l t r : Forest} {x cap D : ℤ} {i : Fin 3}

def Outer (c : CyclicLabelledContour V) (E : ℕ) (level cap : ℤ) : Prop :=
  ∃ A B, A ≤ E ∧ B ≤ E ∧ c.corner A = c.corner B ∧ c.label (c.corner A) ≤ cap ∧
    ∀ j ≤ E, c.label (c.corner j) ≤ level → A < j ∧ j < B

theorem ascent_outer
    (ha : Ascent K R D (wallPattern K R (G + 2)) x t)
    (hR : 2 ≤ R) (hG : 0 < G) (hh : cap ≤ band K R)
    (hn : ¬Blocked c E (-3 * band K R) cap (G * (R / 2)))
    (hr : Region c 0 E cap A t x) (ht : Reads c A (sites t x))
    (hj : ∀ j ≤ E, c.label (c.corner j) ≤ -((K : ℤ) * R) →
      A ≤ j ∧ j ≤ A + 2 * t.numNodes) :
    Outer c E (-((K : ℤ) * R)) cap := by
  induction ha generalizing A with
  | base h => exact (hn (protected_chain_blocked hr h hR hG hh)).elim
  | @step x l t r i hx hl hu h ih =>
    rcases lt_or_ge cap x with hcap | hcap
    · apply ih (hr.graft hcap).1 ht.graft
      intro j he hv
      have hs := hj j he hv
      exact hr.2.2.1.inside hl hu hs.1 hs.2 hv
    let B := A + 2 * (graft l i t r).numNodes
    have h₀ : c.label (c.corner A) = x := by
      have he := (hr.2.2.1 0 (by rw [sites_size]; omega)).1
      rwa [Nat.add_zero, sites_first] at he
    have hb : B ≤ E := hr.2.1
    have h₁ : c.corner A = c.corner B := ht.endpoints
    have hp : 0 ≤ (K : ℤ) * R := by positivity
    have hx' : -((K : ℤ) * R) < x := by have := hx.1; omega
    refine ⟨A, B, (Nat.le_add_right _ _).trans hb, hb, h₁, h₀.trans_le hcap, ?_⟩
    intro j he hv
    obtain ⟨hleft, hright⟩ := hj j he hv
    refine ⟨lt_of_le_of_ne hleft ?_, lt_of_le_of_ne hright ?_⟩
    · intro heq
      rw [← heq, h₀] at hv
      omega
    intro heq
    rw [heq] at hv
    change c.label (c.corner B) ≤ _ at hv
    rw [← h₁, h₀] at hv
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
