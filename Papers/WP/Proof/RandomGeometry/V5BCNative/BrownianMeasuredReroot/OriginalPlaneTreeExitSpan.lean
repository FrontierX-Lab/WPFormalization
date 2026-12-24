import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitLabel

/-! A low exit bounds every earlier label by the triangle inequality. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

theorem Flight.ceiling (hf : Flight c.contour n m w low right P s t)
    (hd : Departure a b P L s t) (hm : Landing c.contour 0 mid m)
    (ho : Outside c.contour n a b right high)
    (hb : b ≤ n) (hu : z - 8 * r ≤ mid) (hv : z - 8 * r ≤ high)
    (hw : mid + 2 ≤ z + r)
    (hl : ∀ j, a ≤ j → j ≤ b → z - 8 * r ≤ c.contour.label (c.contour.corner j))
    (he : c.contour.label (c.contour.corner (s L)) ≤ z + r)
    (hj : j ≤ L) : c.contour.label (c.contour.corner (s j)) ≤ z + 10 * r := by
  obtain ⟨h₁, h₂, _⟩ := hd.2.1 L le_rfl
  have hh := hm.envelope ho hl hu hv h₁ h₂ hb
  obtain ⟨_, _, hp⟩ := hf.1
  have ht := portion_dist hp hj hd.1.le
  rw [SimpleGraph.dist_comm] at ht
  have hc := c.repointed_successorGraph_connected
  have h₃ := (hf.controls hc hd.1.le).2.1
  have h₄ := (hf.controls hc (hj.trans hd.1.le)).2.1
  have h₅ := (label_lipschitz c (some (c.contour.corner m))
    (some (c.contour.corner (s j)))).2
  have h₆ := (label_lipschitz c (some (c.contour.corner (s L)))
    (some (c.contour.corner (s j)))).2
  simp only [CyclicLabelledContour.pointedLabel, hm.2.1] at h₅ h₆
  unfold clockVertex at hh h₃ h₄
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
