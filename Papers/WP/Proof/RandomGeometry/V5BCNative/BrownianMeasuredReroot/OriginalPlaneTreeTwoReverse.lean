import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoMass

/-! Exchanging the two poles preserves the minimum label and the depth conditioning. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {m K R G H Q b : ℕ} {D : ℤ}

theorem origin_dist (hm : 0 < m) (t : PlaneLabelledTree m) :
    let c := originalPlaneLabelledTreeContour hm t
    (c.contour.successorGraph.dist (origin c) none : ℤ) =
      -floorLabel (originalPlaneSpatialTree t) 0 + 1 := by
  intro c
  have h₀ : c.contour.pointedLabel (origin c) = 0 := ((tracks_contour hm t).region 0).first
  have he : c.contour.minimum = floorLabel (originalPlaneSpatialTree t) 0 :=
    le_antisymm (minimum_le_floor hm t) (floor_le_minimum hm t)
  rw [pointed_dist, h₀, he, zero_sub]

theorem swap_floor (hm : 0 < m) (q t : PlaneLabelledTree m) (hw : Swaps hm q t) :
    floorLabel (originalPlaneSpatialTree q) 0 = floorLabel (originalPlaneSpatialTree t) 0 := by
  obtain ⟨e, φ, h, h₀, h₁⟩ := hw
  have hd := origin_dist hm q
  have hd' := origin_dist hm t
  dsimp only at hd hd'
  rw [← h.2.2.2, h₀, h₁, SimpleGraph.dist_comm, hd'] at hd
  omega

def ReverseTree (H Q B : ℕ) (D : ℤ) (v : Forest) : Prop :=
  floorLabel v 0 ≤ -D ∧ ∃ (m : ℕ) (hm : 0 < m) (q : PlaneLabelledTree m),
    v = originalPlaneSpatialTree q ∧ ReverseGrowth (originalPlaneLabelledTreeContour hm q) H Q B

theorem reverse_tree {v t : Forest} (hw : Reversal v t)
    (ha : Ascent K R D (wallPattern K R (G + 2)) 0 t)
    (hR : 2 ≤ R) (hG : 0 < G) (hd : 3 * band K R ≤ D)
    (hh : H ≤ band K R) (hu : 2 * H ≤ G * (R / 2)) (hq : K * R ≤ Q) (hq' : Q ≤ H)
    (hb : 0 < b) (hb' : H + (b : ℤ) ≤ D)
    (h₁ : Flat t 0 (-1) (-(H : ℤ)) b) (h₂ : Flat t 0 (-1) (-(Q : ℤ)) b) :
    ReverseTree H Q (8 * b) D v := by
  obtain ⟨m, hm, q, u, rfl, rfl, h, hs⟩ := hw
  have he := ha.hits
  refine ⟨(swap_floor hm q u h).trans_le he, m, hm, q, rfl, ?_⟩
  rw [show 8 * b = 4 * (2 * b) by omega]
  exact reverse_original hm q u h ha hR hG hd hh hu hq hq'
    (tight_at hm u hs h₁ hb (by omega)) (tight_at hm u hs h₂ hb (by omega))

theorem ReverseTree.growth (hm : 0 < m) (q : PlaneLabelledTree m)
    (h : ReverseTree H Q b D (originalPlaneSpatialTree q)) :
    ReverseGrowth (originalPlaneLabelledTreeContour hm q) H Q b := by
  obtain ⟨_, n, hn, t, he, hg⟩ := h
  have hq : (⟨m, q⟩ : Σ k, PlaneLabelledTree k) = ⟨n, t⟩ := originalForest_inj he
  cases hq
  exact hg

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
