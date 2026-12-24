import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeCircuit

/-! The entry-side potential detects the relative order of the first-record endpoints. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem Traversal.layers (g : Traversal c l a j k) (h : Closes c l a j k f) (b : Fin n) :
    ∑ i ∈ Flux.layers c (z c b), f (i, false) = levelFlag (z c k) (z c b) := by
  calc
    _ = ∑ i ∈ Flux.layers c (z c b), if i = j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      exact fun _ hi => g.wrapped_current h (mem_layers.mp hi).1
    _ = _ := by
      have hh : wrapped c j := ⟨_, g.2.1, g.2.2.1⟩
      have hl := target_level g.2.1
      have he : z c j ≤ z c b ↔ z c k < z c b := by omega
      simp [mem_layers, hh, he, levelFlag]

theorem Traversal.entry (g : Traversal c l a j k) (h : Closes c l a j k f)
    (hy : Potential c p f y) (hb : first c b) (ho : ¬Occurs c l (vertex c a) (vertex c j)
      (vertex c b)) :
    ∃ d, c.dartVertex d = none ∧ y (b, false) - y d = levelFlag (z c a) (z c b) := by
  obtain ⟨d, hd, hs⟩ := hy.telescope hb
  rw [g.layers h b] at hs
  have hx : y (b, false) - y (b, true) = f (b, false) := hy.2 _
  have hi : current l (b, false) = 0 := by
    by_contra he
    exact ho (g.2.2.2.2.occurs_support he).1
  have he : b ≠ j := by intro h'; subst b; exact ho g.2.2.2.2.occurs_end
  rw [h b, hi, ite_eq_right he] at hx
  simp only [chargeAt, hb, ↓reduceIte] at hx
  exact ⟨d, hd, by linarith only [hs, hx]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
