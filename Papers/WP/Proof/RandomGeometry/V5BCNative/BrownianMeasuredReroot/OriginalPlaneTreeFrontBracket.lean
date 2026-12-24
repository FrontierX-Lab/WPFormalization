import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontOrigin

/-! An exterior vertex or a low record would supply one of the two desired drops. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

theorem OnCost.exterior (ho : OnCost c.contour m w (clockVertex c.contour j) B)
    (hm : Landing c.contour 0 mid m) (hh : Landing c.contour 0 high h)
    (hd : mid ≤ high) (he : Exterior c.contour n u (c.contour.corner j))
    (hu : high < u) : OnCost c.contour m w (clockVertex c.contour h) B := by
  apply ho.pull c.repointed_successorGraph_connected
  have hv := hm.dist hh
  rw [abs_of_nonpos (sub_nonpos.mpr hd)] at hv
  have hx := (label_lipschitz c (some (c.contour.corner m)) (some (c.contour.corner j))).2
  simp only [CyclicLabelledContour.pointedLabel, hm.2.1] at hx
  have hy := he.distance hh hu
  rw [SimpleGraph.dist_comm] at hy
  unfold clockVertex
  omega

theorem OnCost.no_low_record {i : Fin n} (hm : Landing c.contour 0 mid m)
    (hl : Landing c.contour 0 low l) (hd : low ≤ mid)
    (hn : ¬OnCost c.contour m w (clockVertex c.contour l) B)
    (ho : OnCost c.contour m w (vertex c i) 0) (hi : first c i) : low < z c i := by
  by_contra! h
  have he : Landing c.contour 0 (z c i) i.val := by
    refine ⟨Nat.zero_le _, z_eq c i, ?_⟩
    intro k _ hk
    let j : Fin n := ⟨k, hk.trans i.isLt⟩
    exact (hi j hk).trans_eq (z_eq c j).symm
  have hx : vertex c i = clockVertex c.contour i.val := by
    rw [clockVertex, c.contour_corner_fin]
    rfl
  rw [hx] at ho
  exact hn ((ho.mono _).record hm hl hd he h)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
