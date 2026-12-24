import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitSpan

/-! Restrict the lifted path to the first departure and keep its last arriving corner. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

def Cap (s t : ℕ → ℕ) (L j : ℕ) := if j ≤ L then t j else s j

theorem cap_last (s t : ℕ → ℕ) (L : ℕ) : Cap s t L (L + 1) = s (L + 1) :=
  ite_eq_right (by omega)

theorem Flight.initial (hf : Flight C E m w low right P s t) (hd : Departure a b P L s t)
    (hh : ∀ j ≤ L + 1, C.label (C.corner (s j)) ≤ high) :
    ∃ d, LowCrossing C E (s 0) (s (L + 1)) (L + 1) d high s (Cap s t L) := by
  obtain ⟨d, _, hp⟩ := hf.1
  refine ⟨d, le_rfl, (cap_last s t L).ge, ?_, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, he, h₃, _⟩ := hp.2.2.1 j (hj.trans hd.1)
    refine ⟨h₁, ?_, ?_, h₃, hh _ hj⟩ <;> unfold Cap <;> split <;> first | assumption | rfl
  intro j hj
  rw [Cap, ite_eq_left (show j ≤ L by omega)]
  exact hp.2.2.2 j (hj.trans_le hd.1)

theorem Flight.exterior_end (hf : Flight C E m w low right P s t)
    (hd : Departure a b P L s t) (hs : Shuns C E u P s)
    (ho : Outside C E a b right u) :
    if right then s (L + 1) < a else b < s (L + 1) := by
  obtain ⟨_, _, hp⟩ := hf.1
  have ht := hs.restrict ho hd.1 (hp.2.2.1 (L + 1) hd.1).1 rfl
  have := hd.2.2
  split at ht <;> split <;> first | omega | contradiction

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
