import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitCost

/-! The chosen path avoids every corner from which exact descent meets the upper neighbor. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

def Shuns (C : CyclicLabelledContour V) (E : ℕ) (u : ℤ) (P : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ j ≤ P, ¬ Exterior C E u (C.corner (s j))

theorem Flight.shuns (hf : Flight c.contour n m w low right P s t)
    (hm : Landing c.contour 0 mid m) (hh : Landing c.contour 0 high h)
    (hd : mid ≤ high) (hu : high < u)
    (hn : ¬OnCost c.contour m w (clockVertex c.contour h) B) :
    Shuns c.contour n u P s := by
  intro j hj he
  have ht := (hf.controls c.repointed_successorGraph_connected hj).1
  exact hn ((ht.mono B).exterior hm hh hd he hu)

def Outside (C : CyclicLabelledContour V) (E a b : ℕ) (right : Bool) (u : ℤ) : Prop :=
  if right then ∀ i, b ≤ i → i ≤ E → u ≤ C.label (C.corner i)
  else ∀ i ≤ a, u ≤ C.label (C.corner i)

theorem Shuns.restrict (hs : Shuns C E u P s) (h : Outside C E a b right u)
    (hi : i ≤ P) (hj : j ≤ E) (he : C.corner j = C.corner (s i)) :
    if right then j < b else a < j := by
  unfold Outside at h
  cases right
  · change a < j
    change ∀ k ≤ a, u ≤ C.label (C.corner k) at h
    by_contra! ha
    exact hs _ hi ⟨j, hj, he, Or.inl (fun k hk => h _ (hk.trans ha))⟩
  change j < b
  change ∀ k, b ≤ k → k ≤ E → u ≤ C.label (C.corner k) at h
  by_contra! hb
  exact hs _ hi ⟨j, hj, he, Or.inr (fun k hk => h k (hb.trans hk))⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
