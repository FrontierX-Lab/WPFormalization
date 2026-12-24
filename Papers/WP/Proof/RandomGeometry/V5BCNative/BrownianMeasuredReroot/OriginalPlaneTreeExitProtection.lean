import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitRuling

/-! The chosen initial side forces a start outside the barrier but inside the ancestor. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

def Marked (C : CyclicLabelledContour V) (a b A T : ℕ) (right : Bool) (d : ℤ) : Prop :=
  ∃ i, a ≤ i ∧ i ≤ b ∧ (if right then T ≤ i else i ≤ A) ∧ C.label (C.corner i) ≤ d

theorem Flight.inner (hf : Flight C E m w low right P s t)
    (hs : Shuns C E u P s) (ho : Outside C E a b right u)
    (hg : Marked C a b A T right mid) (h : mid < low) (hb : b ≤ E) :
    a ≤ s 0 ∧ s 0 ≤ b ∧ (if right then T ≤ s 0 else s 0 ≤ A) := by
  have ht := hf.at_start.1
  have hv := hs.restrict ho (Nat.zero_le P) ht rfl
  have hh := hf.2.2.1
  obtain ⟨i, hi, hj, he, hm⟩ := hg
  cases right
  · change a < s 0 at hv
    change i ≤ A at he
    change ∀ j ≤ s 0, low ≤ C.label (C.corner j) at hh
    have hx : s 0 < i := lt_of_not_ge fun he => h.not_ge ((hh i he).trans hm)
    exact ⟨hv.le, hx.le.trans hj, hx.le.trans he⟩
  change s 0 < b at hv
  change T ≤ i at he
  change ∀ j, s 0 ≤ j → j ≤ E → low ≤ C.label (C.corner j) at hh
  have hx : i < s 0 := lt_of_not_ge fun he => h.not_ge ((hh i he (hj.trans hb)).trans hm)
  exact ⟨hi.trans hx.le, hv.le, he.trans hx.le⟩

def Locked (C : CyclicLabelledContour V) (E a b : ℕ) (u : ℤ) : Prop :=
  ∀ i j, a ≤ i → i ≤ b → j ≤ E → C.corner i = C.corner j → (j < a ∨ b < j) →
    Exterior C E u (C.corner i)

theorem Flight.locked (hf : Flight C E m w low right P s t)
    (hs : Shuns C E u P s) (hh : Locked C E a b u)
    (hi : i ≤ P) (ha : a ≤ s i) (hb : s i ≤ b) :
    a ≤ t i ∧ t i ≤ b := by
  obtain ⟨_, _, hp⟩ := hf.1
  obtain ⟨_, ht, he, _⟩ := hp.2.2.1 i hi
  by_contra! h
  exact hs i hi (hh _ _ ha hb ht he (by omega))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
