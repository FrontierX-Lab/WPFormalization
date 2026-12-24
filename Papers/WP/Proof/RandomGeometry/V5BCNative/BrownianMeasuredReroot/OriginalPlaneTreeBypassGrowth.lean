import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassLoop

/-! The winding cost in the original coding grows exactly twice as fast as record depth. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

theorem record_growth {H Q M : ℕ} {level low : ℤ}
    (h₀ : z c (start c) = 0) (hi : first c i) (hj : first c j)
    (hz : z c i = -(H : ℤ)) (hw : z c j = -(Q : ℤ))
    (hh : Q ≤ H) (hl : z c j ≤ level) (hd : low ≤ -2 * (H : ℤ))
    (hm : c.contour.pointedLabel none < low) (hu : 2 * H ≤ M)
    (ha : ∀ cap < 0, ¬Blocked c.contour n low cap M → Outer c.contour n level cap) :
    Growth c (some (c.vertex i)) (some (c.vertex j)) (2 * (H - Q)) 0 := by
  intro N ht
  rcases le_or_gt (2 * H) N with hh' | hh'
  · obtain ⟨m, h₁, h₂⟩ := first_twist hj
    exact ⟨m, h₁, by omega⟩
  let cap := z c i + (N / 2 : ℕ)
  have hc : cap < 0 := by unfold cap; omega
  have hs := first_side hi (show low ≤ z c i by omega)
  have hb : ¬Blocked c.contour n low cap M :=
    ht.crossing (show low ≤ z c i - (N / 2 : ℕ) by omega) le_rfl hm
      (hc.trans_eq h₀.symm) hs (hh'.le.trans hu)
  obtain ⟨m, h₁, h₂⟩ := (ha cap hc hb).twist hj hl (hc.trans_eq h₀.symm)
  unfold cap at h₂
  exact ⟨m, h₁, by omega⟩

theorem record_original {m K R G H Q : ℕ} {D : ℤ} (hm : 0 < m) (q : PlaneLabelledTree m)
    (ha : Ascent K R D (wallPattern K R (G + 2)) 0 (originalPlaneSpatialTree q))
    (hR : 2 ≤ R) (hG : 0 < G) (hd : 3 * band K R ≤ D)
    (hh : H ≤ band K R) (hu : 2 * H ≤ G * (R / 2)) (hq : K * R ≤ Q) (hq' : Q ≤ H) :
    let a := originalPlaneLabelledTreeContour hm q
    ∀ i j, first a i → first a j → z a i = -(H : ℤ) → z a j = -(Q : ℤ) →
      Growth a (some (a.vertex i)) (some (a.vertex j)) (2 * (H - Q)) 0 := by
  intro a i j hi hj hz hw
  have h₀ : z a (start a) = 0 := (z_eq a (start a)).symm.trans
    (((tracks_contour hm q).region 0).first)
  have hm' : a.contour.pointedLabel none < -3 * band K R := by
    have hm'' : a.contour.minimum ≤ -D :=
      (minimum_le_floor hm q).trans ha.hits
    rw [CyclicLabelledContour.pointedLabel]
    omega
  apply record_growth h₀ hi hj hz hw hq' (show z a j ≤ -((K : ℤ) * R) by omega)
    (by omega) hm' hu
  exact fun _ hc => outer_original hm q ha hR hG (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
