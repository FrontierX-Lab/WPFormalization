import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldCrossing

/-! Apply the obstruction to any tracked residual forest in a larger
tree. The surrounding ancestors protect both endpoints of its interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A K R G : ℕ} {D x cap : ℤ} {t : Forest}

theorem Region.ascent (h : Region c a b cap A t x) (hb : b ≤ E)
    (hw : Ascent K R D (wallPattern K R (G + 2)) 0 t)
    (hK : 0 < K) (hR : 2 ≤ R) (hG : 0 < G) (hD : 3 * band K R < D)
    (hx : x - (K : ℤ) * R ≤ cap) (hx' : cap < x) :
    Shield c E a b A (A + 2 * t.numNodes) (x - 3 * band K R)
      (x - (K : ℤ) * R) (G * (R / 2)) := by
  have hd := hw.hits
  have hm : 0 < t.numNodes := by
    cases t with
    | nil =>
      have h₀ : 0 < band K R := by unfold band; positivity
      rw [floorLabel] at hd
      omega
    | node => rw [BinaryTree.numNodes]; omega
  obtain ⟨⟨m, q⟩, he⟩ := originalForest_surj t
  change originalPlaneSpatialTree q = t at he
  subst t
  rw [original_size] at hm ⊢
  have hh := h.2.1
  rw [original_size] at hh
  have ht := Tracks.wallSlot hm q h.2.2.1 (hh.trans hb)
    (show floorLabel (originalPlaneSpatialTree q) 0 + x < x - 3 * band K R by omega)
  have hg := h.endpoints hx'
  have hv := Anchor.swap hx h.2.2.2.1 h.2.2.2.2 hg.1 hg.2
  rw [original_size] at hv
  refine ht.shield (by omega) hv ?_
  intro n hn s u hc
  rw [show x - 3 * band K R - x = -3 * band K R by omega,
    show x - (K : ℤ) * R - x = -((K : ℤ) * R) by omega] at hc
  exact Ascent.obstructs hm q hw hR hG hn hc

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
