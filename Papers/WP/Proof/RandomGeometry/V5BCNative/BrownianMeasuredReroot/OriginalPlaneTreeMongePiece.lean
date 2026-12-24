import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeCurrent

/-! Closing an interior path charges exactly one wrapped edge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

def Traversal (c : FiniteLabelledContour V n) (l : List (Dart n)) (a j k : Fin n) : Prop :=
  first c a ∧ c.target j = some k ∧ k < j ∧ plain c l ∧ Route c l (vertex c a) (vertex c j)

def Closes (c : FiniteLabelledContour V n) (l : List (Dart n)) (a j k : Fin n)
    (f : Dart n → ℝ) : Prop :=
  ∀ d, f (d, false) = current l (d, false) + (if d = j then 1 else 0) +
    (chargeAt c (z c a) d - chargeAt c (z c k) d)

theorem Traversal.potential (g : Traversal c l a j k) (p : c.OppositeCornerPairing)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1) :
    ∃ f y, Closes c l a j k f ∧ Potential c p f y := by
  obtain ⟨ha, ht, hk, _, hr⟩ := g
  obtain ⟨r, hh, _, _, hf⟩ := first_plain (target_first_wrap ht hk) ha
  have hc := hr.append (prepend_target ht hh)
  obtain ⟨y, hy⟩ := potential_exists c p hn hv hc.closed
  refine ⟨_, y, ?_, hy⟩
  intro d
  rw [current_append, current, hf]
  simp [dartFlip, add_assoc]

theorem plain.uncharged (h : plain c l) (hw : wrapped c i) : current l (i, false) = 0 := by
  by_contra he
  obtain ⟨j, ht, hj⟩ := hw
  have hx (b : Bool) (hd : (i, b) ∈ l) : False := by
    obtain ⟨k, hk, hl⟩ := h _ hd
    change c.target i = _ at hk
    obtain rfl := Option.some.inj (ht.symm.trans hk)
    exact hj.not_ge hl.le
  rcases current_support he with h₀ | h₁
  · exact hx false h₀
  · exact hx true h₁

theorem Traversal.wrapped_current (g : Traversal c l a j k)
    (h : Closes c l a j k f) (hw : wrapped c i) :
    f (i, false) = if i = j then 1 else 0 := by
  have hn : ¬ first c i := by
    obtain ⟨q, hq, hl⟩ := hw
    exact fun he => hl.not_ge (target_first he hq).1.le
  rw [h i, g.2.2.2.1.uncharged hw]
  simp [chargeAt, hn]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
