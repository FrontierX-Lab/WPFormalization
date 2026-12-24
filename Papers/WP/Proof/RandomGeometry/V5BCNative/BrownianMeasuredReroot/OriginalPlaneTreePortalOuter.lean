import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalLabel

/-! Follow an extremal stopping line while retaining the outside condition. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}

def Leading (C : CyclicLabelledContour V) (E : ℕ) (right : Bool) (d : ℤ) (a b : ℕ) : Prop :=
  if right then ∀ j, b ≤ j → j ≤ E → d ≤ C.label (C.corner j)
  else ∀ j ≤ a, d ≤ C.label (C.corner j)

def Entire (C : CyclicLabelledContour V) (E a b : ℕ) : Prop :=
  ∀ u v, a ≤ u → u ≤ b → v ≤ E → C.corner u = C.corner v → a ≤ v ∧ v ≤ b

theorem Leading.exterior (h : Leading C E right d a b) (hab : a ≤ b) (he : b ≤ E)
    (hc : C.corner a = C.corner b) : Exterior C E d (C.corner a) := by
  cases right
  · exact ⟨a, le_trans hab he, rfl, Or.inl h⟩
  exact ⟨b, he, hc.symm, Or.inr h⟩

theorem Leading.lower (h : Leading C E right d a b)
    {p q : ℕ} (hp : a < p) (_hq : q < b)
    (hl : Piece C a (p - 1) (x + d) l) (hr : Piece C (q + 1) b (x + d) r)
    (hs : 0 < floorLabel (side right l r) x)
    (hc : d ≤ C.label (C.corner p)) (hc' : C.corner p = C.corner q) :
    Leading C E right d p q := by
  cases right
  · change 0 < floorLabel l x at hs
    change ∀ j ≤ a, d ≤ C.label (C.corner j) at h
    change ∀ j ≤ p, d ≤ C.label (C.corner j)
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · by_cases hv : j ≤ a
      · exact h j hv
      have hb := hl.bottom (by omega : a ≤ j) (by omega)
      rw [floor_shift] at hb
      omega
    exact hc
  · change 0 < floorLabel r x at hs
    change ∀ j, b ≤ j → j ≤ E → d ≤ C.label (C.corner j) at h
    change ∀ j, q ≤ j → j ≤ E → d ≤ C.label (C.corner j)
    intro j hj hj'
    rcases lt_or_eq_of_le hj with hj | rfl
    · by_cases hv : b ≤ j
      · exact h j hv hj'
      have hb := hr.bottom (by omega : q + 1 ≤ j) (by omega)
      rw [floor_shift] at hb
      omega
    exact hc' ▸ hc

theorem Piece.child (hp : Piece C a b (x + d) (graft l i t r))
    (h : Leading C E right d a b) (hx : 0 < x)
    (hs : 0 < floorLabel (side right l r) x) :
    ∃ p q, a < p ∧ p ≤ q ∧ q < b ∧ Piece C p q (offspring x i + d) t ∧
      Leading C E right d p q ∧ Fence C a b p q ∧ Piece C a (p - 1) (x + d) l ∧
      Piece C (q + 1) b (x + d) r := by
  obtain ⟨p, q, hl, hq, hr, hu, hv, hw, hf⟩ := hp.split
  rw [show offspring (x + d) i = offspring x i + d by unfold offspring; omega] at hv
  refine ⟨p, q, hl, hq, hr, hv, h.lower hl hr hu hw hs ?_ hv.ends.2, hf, hu, hw⟩
  rw [hv.ends.1, offspring]
  omega

theorem valid.piece {p : Frames} (hp : valid right y x p) (hy : 0 ≤ y)
    (ht : Piece C a b (x + d) (plug p t)) (hh : Leading C E right d a b)
    (he : b ≤ E) (hs : Entire C E a b) :
    ∃ u v, u ≤ v ∧ v ≤ E ∧ Piece C u v (y + d) t ∧
      Leading C E right d u v ∧ Entire C E u v := by
  induction p generalizing a b x with
  | nil =>
    rw [valid] at hp
    subst x
    exact ⟨a, b, ht.1.symm ▸ Nat.le_add_right _ _, he, ht, hh, hs⟩
  | cons e p ih =>
    obtain ⟨i, l, r⟩ := e
    rw [valid] at hp
    rw [plug] at ht
    obtain ⟨u, v, hl, _, hr, hc, ho, hf, _⟩ := ht.child hh (by omega) hp.2.1
    refine ih hp.2.2 hc ho (by omega) ?_
    intro m n hm hm' hn hmn
    have hv := hs m n (by omega) (by omega) hn hmn
    exact hf.1 m n hm hm' hv.1 hv.2 hmn

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
