import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitProtection

/-! Locate the first exit edge and bound both its labels by the low ancestor. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

def Departure (a b P L : ℕ) (s t : ℕ → ℕ) : Prop :=
  L < P ∧ InStrip a b L s t ∧ (s (L + 1) < a ∨ b < s (L + 1))

theorem Flight.depart (hf : Flight C E m w low right P s t)
    (hs : Shuns C E u P s) (hh : Locked C E a b u)
    (hi : a ≤ s 0 ∧ s 0 ≤ b) (he : s P < a ∨ b < s P) :
    ∃ L, Departure a b P L s t := by
  have hz : ∃ i, s i < a ∨ b < s i := ⟨P, he⟩
  let d := Nat.find hz
  have h₁ : d ≤ P := Nat.find_min' hz he
  have h₂ : s d < a ∨ b < s d := Nat.find_spec hz
  have h₃ : 0 < d := by
    by_contra! hd
    rw [show d = 0 by omega] at h₂
    omega
  refine ⟨d - 1, by omega, ?_, by rwa [Nat.sub_add_cancel h₃]⟩
  intro j hj
  have hx : ¬(s j < a ∨ b < s j) := Nat.find_min hz (show j < d by omega)
  exact ⟨by omega, by omega, hf.locked hs hh (by omega) (by omega) (by omega)⟩

theorem Flight.depart_high (hf : Flight C E m w low right P s t)
    (hd : Departure a b P L s t)
    (ha : C.label (C.corner a) ≤ z + r) (hb : C.label (C.corner b) ≤ z + r) :
    C.label (C.corner (s L)) ≤ z + r ∧ C.label (C.corner (s (L + 1))) ≤ z + r + 1 := by
  obtain ⟨_, _, hp⟩ := hf.1
  have he := (hp.2.2.1 L hd.1.le).2.2.1
  obtain ⟨_, _, h₁, h₂⟩ := hd.2.1 L le_rfl
  rw [he]
  rcases hd.2.2 with hl | hr
  · have h₃ := (hp.2.2.2 L hd.1).resolve_left (fun h => h.1.not_ge (by omega))
    have h₄ := h₃.2.1
    rcases h₁.eq_or_lt with h | h
    · rw [← h] at h₄ ⊢
      omega
    have := h₃.2.2 a hl h
    omega
  have h₃ := (hp.2.2.2 L hd.1).resolve_right (fun h => h.1.not_ge (by omega))
  have h₄ := h₃.2.1
  rcases h₂.eq_or_lt with h | h
  · rw [h] at h₄ ⊢
    omega
  have := h₃.2.2 b h hr
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
