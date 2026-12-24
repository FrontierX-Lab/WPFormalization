import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitFlip

/-! Extend an interior detour back to the given start and distant mark. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

theorem Flight.via (hf : Flight C E m w low right P s t) (hc : C.successorGraph.Connected)
    (hj : j ≤ P) (hv : Via C (s 0) l (s j) (j + B)) :
    OnCost C m w (clockVertex C l) B := by
  have h₁ := (hf.controls hc hj).2.2
  have h₂ := hf.2.2.2
  have h₃ := hc.dist_triangle (u := clockVertex C m) (v := clockVertex C (s 0))
    (w := clockVertex C l)
  have h₄ := hc.dist_triangle (u := clockVertex C l) (v := clockVertex C (s j)) (w := w)
  unfold OnCost clockVertex
  unfold Via at hv
  unfold clockVertex at h₁ h₂ h₃ h₄
  omega

def NearSide (C : CyclicLabelledContour V) (a b A T : ℕ) (right : Bool) (z : ℤ)
    (r : ℕ) : Prop :=
  ∀ i, a ≤ i → i ≤ b → (if right then T ≤ i else i ≤ A) →
    z - 2 * r ≤ C.label (C.corner i)

theorem Departure.near_side (hd : Departure a b P L s t)
    (hs : NearSide C a b A T right z r) (ha : a < T) (hb : A < b)
    (he : if right then s (L + 1) < a else b < s (L + 1)) :
    ∀ j ≤ L + 1, (if right then T ≤ Cap s t L j else Cap s t L j ≤ A) →
      z - 2 * r ≤ C.label (C.corner (Cap s t L j)) := by
  intro j hj
  rcases hj.eq_or_lt with h | h
  · subst j
    rw [cap_last]
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢ <;> omega
  rw [Cap, ite_eq_left (show j ≤ L by omega)]
  obtain ⟨_, _, h₁, h₂⟩ := hd.2.1 j (by omega)
  exact hs _ h₁ h₂

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
