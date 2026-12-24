import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateControl

/-! Whichever side is selected, the corresponding gate forces a drop to the lower neighbor. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

theorem Gate.force (hg : Gate c.contour n right z S r B top)
    (hf : Flight c.contour n m w low right P s t)
    (hm : Landing c.contour 0 mid m) (hl : Landing c.contour 0 low l)
    (hd : low ≤ mid) (hz : z - S < low) (hz' : mid < z + S)
    (hs : Shuns c.contour n (z + S) P s) (hr : S + 2 ≤ r)
    (hw : c.contour.pointedLabel w < z - 8 * r ∨ top < c.contour.pointedLabel w) :
    OnCost c.contour m w (clockVertex c.contour l) B := by
  obtain ⟨a, b, A, q, d, hD, _, hb, ha, ht, h₁, h₂, he, ho, h₃, h₄, h₅,
    hT, hU, h₆, h₇, h₈, h₉, g⟩ := hg
  have hx : z + 10 * r < d := by omega
  have hu : Outside c.contour n a b right (z + S) := ho
  have hm' : Marked c.contour a b A (A + 2 * q.numNodes) right (z - S) := h₅
  have hp : Protects c.contour n a b A (A + 2 * q.numNodes) (z + S) d := ⟨h₆, h₇⟩
  have hn : NearSide c.contour a b A (A + 2 * q.numNodes) right z r := h₄
  have hk : Locked c.contour n a b (z + S) := fun i j h₁ h₂ h₃ h₄ h₅ =>
    (he i j h₁ h₂ h₃ h₄ h₅).2
  obtain ⟨hs₁, hs₂, hs₃⟩ := hf.inner hs hu hm' hz hb
  obtain ⟨L, hL⟩ := hf.depart hs hk ⟨hs₁, hs₂⟩ (hf.leave hw h₃)
  have hh := hf.gate_ceiling hL hm hu hb (by omega) hz' hr
    (fun j h₁ h₂ => (h₃ j h₁ h₂).1) h₁ h₂
  obtain ⟨i, j, hi, hj⟩ := g.boundaries hT (by omega) (by omega)
  have hy := hf.force_via c.repointed_successorGraph_connected hs hu ha ht (by omega)
    hL hs₃ hp hn hh hT hU g hD h₈ h₉ hx hi hj
  obtain ⟨k, hq, hv⟩ := hn.aligned hu ha.le (by omega) ht.le hb (by omega) (by omega) hi hj
  rw [hv] at hy
  exact hy.record hm hl hd hq (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
