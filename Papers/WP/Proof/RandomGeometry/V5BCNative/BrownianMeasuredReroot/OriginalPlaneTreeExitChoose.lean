import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitPrefix

/-! Low corner changes cannot skip the barrier on a path that avoids the exterior. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

def Protects (C : CyclicLabelledContour V) (E a b A T : ℕ) (u x : ℤ) : Prop :=
  (∀ i j, a ≤ i → i ≤ A → T ≤ j → j ≤ b → C.corner i = C.corner j →
    C.label (C.corner i) < x → Exterior C E u (C.corner i)) ∧
  (∀ i j, A < i → i < T → a ≤ j → j ≤ b → C.corner i = C.corner j →
    C.label (C.corner i) < x → A < j ∧ j < T)

theorem Protects.same {d : ℤ} (h : Protects C E a b A T u d)
    (hi : a ≤ i) (hi' : i ≤ b) (hj : a ≤ j) (hj' : j ≤ b)
    (he : C.corner i = C.corner j) (hu : C.label (C.corner i) < d)
    (hx : ¬Exterior C E u (C.corner i)) : (i ≤ A ↔ j ≤ A) ∧ (T ≤ i ↔ T ≤ j) := by
  have hx' : ¬Exterior C E u (C.corner j) := by rwa [← he]
  have hv : C.label (C.corner j) < d := by rwa [← he]
  have hl (ha : i ≤ A) (hb : T ≤ j) : False := hx (h.1 _ _ hi ha hb hj' he hu)
  have hr (ha : j ≤ A) (hb : T ≤ i) : False := hx' (h.1 _ _ hj ha hb hi' he.symm hv)
  have hm (ha : A < i) (hb : i < T) := h.2 i j ha hb hj hj' he hu
  have hn (ha : A < j) (hb : j < T) := h.2 j i ha hb hi hi' he.symm hv
  have hl' : ¬ (i ≤ A ∧ T ≤ j) := fun h => hl h.1 h.2
  have hr' : ¬ (j ≤ A ∧ T ≤ i) := fun h => hr h.1 h.2
  by_cases h₁ : A < i ∧ i < T
  · have := hm h₁.1 h₁.2
    omega
  by_cases h₂ : A < j ∧ j < T
  · have := hn h₂.1 h₂.2
    omega
  omega

theorem Flight.protected {d : ℤ} (hf : Flight C E m w low right P s t)
    (hd : Departure a b P L s t) (hs : Shuns C E u P s)
    (hh : Protects C E a b A (A + T) u d)
    (he : ∀ j ≤ L, C.label (C.corner (s j)) < d) :
    ProtectedSlot A T (L + 1) s (Cap s t L) := by
  obtain ⟨_, _, hp⟩ := hf.1
  intro j _
  unfold Cap
  split
  · next hj =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hd.2.1 j hj
    exact hh.same h₁ h₂ h₃ h₄ (hp.2.2.1 _ (hj.trans hd.1.le)).2.2.1
      (he _ hj) (hs _ (hj.trans hd.1.le))
  exact ⟨Iff.rfl, Iff.rfl⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
