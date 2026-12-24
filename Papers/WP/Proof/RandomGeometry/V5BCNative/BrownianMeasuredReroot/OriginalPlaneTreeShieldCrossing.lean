import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldComplete
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldAscent

/-! A full successful side tree prevents every crossing of the low strip
whose length is at most the sum of the interior costs. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {m N K R G : ℕ} {D : ℤ} {s t : ℕ → ℕ}

theorem Ascent.obstructs (hm : 0 < m) (q : PlaneLabelledTree m)
    (h : Ascent K R D (wallPattern K R (G + 2)) 0 (originalPlaneSpatialTree q))
    (hR : 2 ≤ R) (hG : 0 < G) (hN : N ≤ G * (R / 2))
    (hc : CrossingBetweenCuts (originalPlaneLabelledTreeContour hm q).contour
      (2 * m) N (-3 * band K R) (-((K : ℤ) * R)) s t) : False := by
  obtain ⟨a, b, l, r, _, hb, hmid, hu, hr⟩ :=
    ascent_shields hm q h (wallPattern_legal _ _ _)
  obtain ⟨u, v, _, ⟨i, _, hi, hlow⟩, ⟨j, hj, hjb, hlow'⟩, hno⟩ :=
    shield_interior hR hG hu hr
  have hleft : s 0 ≤ u := by
    by_contra! hn
    exact hlow.not_ge (hc.2.1 i (hi.trans hn.le))
  have hright : v ≤ t N := by
    by_contra! hn
    exact hlow'.not_ge (hc.2.2 j (hn.le.trans hj) (hjb.trans hb))
  apply hno N hN s t
  · intro p hp
    obtain ⟨hs, ht, he, _, hh⟩ := hc.1.2.2.1 p hp
    obtain ⟨h₁, h₂⟩ := hmid _ hs hh
    rw [he] at hh
    exact ⟨h₁, h₂, hmid _ ht hh⟩
  refine ⟨hleft, hright, ?_, hc.1.2.2.2⟩
  intro p hp
  obtain ⟨hs, ht, he, hl, hh⟩ := hc.1.2.2.1 p hp
  exact ⟨hs, ht, he, hl, hh.trans ((neg_nonpos.mpr (by positivity)).trans
    (show 0 ≤ stripHeight K R by unfold stripHeight; positivity))⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
