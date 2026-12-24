import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeReference

/-! On the opposite side the comparison depends only on the exit levels. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem before_wrap (hi : i < b)
    (hd : a ∈ before c i b) : wrapped c a ∧ c.target a = some i := by
  obtain ⟨ha, he⟩ := (mem_before c).mp hd
  rcases target_order ha with ⟨hl, _⟩ | ⟨hl, _⟩
  · rw [earlier_rank hl, later_rank hi] at he
    omega
  exact ⟨⟨_, ha, hl⟩, ha⟩

theorem Traversal.departure (g : Traversal c l a j k) (h : Closes c l a j k f)
    (hy : Potential c p f y) (ht : c.target b = some i) (hi : i < b)
    (he : z c k ≠ z c i) :
    ∃ d, c.dartVertex d = none ∧ y (b, false) - y d = levelFlag (z c k) (z c i) := by
  have hk : k ≠ i := fun e => he (congrArg (z c) e)
  have hu (q : Fin n) (hw : wrapped c q) (hq : c.target q = some i) :
      f (q, false) = 0 := by
    have hv : q ≠ j := by
      rintro rfl
      exact hk (Option.some.inj (g.2.1.symm.trans hq))
    rw [g.wrapped_current h hw, ite_eq_right hv]
  have hz : ∑ u ∈ before c i b, f (u, false) = 0 := by
    apply Finset.sum_eq_zero
    intro u h₁
    obtain ⟨h₂, h₃⟩ := before_wrap hi h₁
    exact hu _ h₂ h₃
  rw [hy.block ht] at hz
  have hx : y (b, false) - y (b, true) = f (b, false) := hy.2 _
  rw [hu _ ⟨_, ht, hi⟩ ht] at hx
  obtain ⟨d, hd, hs⟩ := hy.telescope (target_first_wrap ht hi)
  rw [g.layers h i] at hs
  exact ⟨d, hd, by linarith only [hs, hx, hz]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
