import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateBand

/-! Apply the one-sided estimate to the path ending at the first departure. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

theorem Flight.force_via (hf : Flight C E m w low right P s t)
    (hc : C.successorGraph.Connected)
    (hs : Shuns C E (z + S) P s) (ho : Outside C E a b right (z + S))
    (ha : a < A) (hb : A + 2 * q.numNodes < b) (hr : 0 < r)
    (hd : Departure a b P L s t)
    (hi : if right then A + 2 * q.numNodes ≤ s 0 else s 0 ≤ A)
    (hp : Protects C E a b A (A + 2 * q.numNodes) (z + S) d)
    (hu : NearSide C a b A (A + 2 * q.numNodes) right z r)
    (hh : ∀ j ≤ L + 1, C.label (C.corner (s j)) ≤ z + 10 * r)
    (hT : Tracks C A (sites q d)) (hU : Reads C A (sites q d))
    (g : ReverseTree (16 * r) r B D q) (hD : 2000 * (16 * r) ≤ D)
    (h₁ : z - 6 * r < floorLabel q d) (h₂ : floorLabel q d ≤ z - 4 * r)
    (h₃ : z + 10 * r < d)
    (hl : Landing C A (floorLabel q d - 1 + r) l)
    (hR : Landing C (A + 2 * q.numNodes) (floorLabel q d - 1 + r) R) :
    OnCost C m w (clockVertex C (if right then R else l)) B := by
  have he := hf.exterior_end hd hs ho
  have hn := hd.near_side hu (by omega) (by omega) he
  have ht := hf.protected hd hs hp (fun j hj => (hh j (by omega)).trans_lt h₃)
  obtain ⟨u, hv⟩ := hf.initial hd hh
  rw [← cap_last s t L] at hv
  apply hf.via hc hd.1
  refine g.oriented hT hU hc hr (by omega) (by omega) hl hR hv (by omega) (by omega)
    hi ?_ ?_ ht
  · rw [cap_last]
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢ <;> omega
  · intro j hj ht'
    have := hn j hj ht'
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
