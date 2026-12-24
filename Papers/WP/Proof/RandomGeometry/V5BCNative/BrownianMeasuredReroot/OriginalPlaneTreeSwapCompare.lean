import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapDescent

/-! Compare a ray in the old map and a ray traced from the opposite
endpoint in the new map. The bound holds simultaneously at all controlled
heights, without a uniqueness assumption. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {U V : Type} {l n : ℕ}
variable {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {c : FiniteLabelledContour V n} {C : c.OppositeCornerPairing}

theorem Alignment.compare {e φ} (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c)
    {H m : ℕ} {b : ℤ} {p : ℕ → ℕ} (hs : Envelope c.contour H b p)
    (γ : ℕ → Option U) (η : ℕ → Option V)
    (hγ : γ 0 = origin a) (hη : η 0 = origin c) (ht : γ m = none)
    (hd : ∀ i < m, a.contour.Down (γ i) (γ (i + 1)))
    (he : ∀ i < H, c.contour.Down (η i) (η (i + 1))) :
    ∀ i ≤ H, i ≤ m → (c.contour.successorGraph.dist (φ (γ (m - i))) (η i) : ℤ) ≤
      2 * b := by
  intro i hi hi'
  have hc := h.reverse_down γ (by rw [hγ, h₀]) hd
  exact hs.diameter hi (fun j => φ (γ (m - j))) η (by
    rw [Nat.sub_zero, ht, h₁]
    rfl) hη (fun j hj => hc j (hj.trans_le hi')) (fun j hj => he j (hj.trans_le hi))

theorem controlled_swap {m H : ℕ} (hm : 0 < m) (q t : PlaneLabelledTree m)
    (hp : Swaps hm q t) (hr : Solo (originalPlaneLabelledTreeContour hm t))
    {b : ℤ} (hb : 0 < b) (hd : floorLabel (originalPlaneSpatialTree t) 0 ≤ -(H : ℤ) - b)
    (hs : smoothScan (originalPlaneSpatialTree t) 0 (-1) (-(H : ℤ)) b) :
    let a := originalPlaneLabelledTreeContour hm q
    let c := originalPlaneLabelledTreeContour hm t
    ∃ e φ, Alignment a (originalPlaneLabelledTreePairing hm q)
      c (originalPlaneLabelledTreePairing hm t) e φ ∧
      (∀ (k : ℕ) (γ : ℕ → Option (PlaneSpatialVertex (originalPlaneSpatialTree q) 0))
        (η : ℕ → Option (PlaneSpatialVertex (originalPlaneSpatialTree t) 0)),
        γ 0 = origin a → η 0 = origin c → γ k = none →
        (∀ i < k, a.contour.Down (γ i) (γ (i + 1))) →
        (∀ i < H, c.contour.Down (η i) (η (i + 1))) →
        ∀ i ≤ H, i ≤ k → (c.contour.successorGraph.dist (φ (γ (k - i))) (η i) : ℤ) ≤
          2 * b) := by
  intro a c
  obtain ⟨e, φ, h, h₀, h₁⟩ := hp
  obtain ⟨p, hu⟩ := (tracks_contour hm t).envelope (H := H)
    (by rw [original_size]; exact originalPlaneSpatialContour_duration t) hr
    (by simpa using hs) hb (by simpa using hd)
  exact ⟨e, φ, h, fun _ γ η => h.compare h₀ h₁ hu γ η⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
