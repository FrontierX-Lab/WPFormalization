import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontBoundary

/-! Meeting a record below the tested level permits an exact rerouting. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

def clockVertex (C : CyclicLabelledContour V) (i : ℕ) := some (C.corner i)

def OnCost (C : CyclicLabelledContour V) (m : ℕ) (w y : Option V) (B : ℕ) : Prop :=
  C.successorGraph.dist (clockVertex C m) y + C.successorGraph.dist y w ≤
    C.successorGraph.dist (clockVertex C m) w + B

theorem OnCost.pull (ho : OnCost C m w y B) (hc : C.successorGraph.Connected)
    (h : C.successorGraph.dist (clockVertex C m) x + C.successorGraph.dist x y ≤
      C.successorGraph.dist (clockVertex C m) y) : OnCost C m w x B := by
  have hh := hc.dist_triangle (u := x) (v := y) (w := w)
  unfold OnCost at *
  omega

theorem OnCost.mono (ho : OnCost C m w y 0) (B : ℕ) : OnCost C m w y B := by
  unfold OnCost at *
  omega

theorem OnCost.down (ho : OnCost c.contour m w y B)
    (hm : Landing c.contour 0 mid m) (hl : Landing c.contour 0 low l)
    (hd : low ≤ mid)
    (hy : (c.contour.successorGraph.dist (clockVertex c.contour l) y : ℤ)
      ≤ low - c.contour.pointedLabel y) : OnCost c.contour m w (clockVertex c.contour l) B := by
  apply ho.pull c.repointed_successorGraph_connected
  have he := hm.dist hl
  rw [abs_of_nonneg (sub_nonneg.mpr hd)] at he
  have hx := (label_lipschitz c (some (c.contour.corner m)) y).1
  rw [CyclicLabelledContour.pointedLabel, hm.2.1] at hx
  unfold clockVertex at *
  omega

theorem OnCost.bottom (ho : OnCost c.contour m w none B)
    (hm : Landing c.contour 0 mid m) (hl : Landing c.contour 0 low l)
    (hd : low ≤ mid) : OnCost c.contour m w (clockVertex c.contour l) B := by
  apply ho.down hm hl hd
  have hh := pointed_dist c.contour (clockVertex c.contour l)
  rw [clockVertex, CyclicLabelledContour.pointedLabel, hl.2.1] at hh
  rw [clockVertex, CyclicLabelledContour.pointedLabel]
  omega

theorem OnCost.record (ho : OnCost c.contour m w (clockVertex c.contour j) B)
    (hm : Landing c.contour 0 mid m) (hl : Landing c.contour 0 low l)
    (hd : low ≤ mid) (hj : Landing c.contour 0 u j) (hu : u ≤ low) :
    OnCost c.contour m w (clockVertex c.contour l) B := by
  apply ho.down hm hl hd
  have hh := hl.dist hj
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hh
  rw [clockVertex, clockVertex, CyclicLabelledContour.pointedLabel, hj.2.1]
  exact hh

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
