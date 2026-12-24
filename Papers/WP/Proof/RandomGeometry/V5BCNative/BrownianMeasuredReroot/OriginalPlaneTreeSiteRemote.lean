import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteGrowth

/-! A failed sample misses every tested barrier on one common side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem SiteReady.remote {n₀ : ℕ} (h : SiteReady A j N B n₀)
    (hA : 0 < A) (hK : 0 < K) (hk : 1 ≤ k) (hU : 5000000 ≤ U)
    (hh : MeshSmall A K k U j) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g) :
    let c := originalPlaneLabelledTreeContour (Nat.succ_pos n) y.1.1
    let z := -gridLevel A j N g
    let s := siteRadius A j N
    ∃ right : Bool, ∀ b < layerCount j,
      ¬Gate c.contour (2 * (n + 1)) right z s (64 * (K * (siteScale j N * 32 ^ b))) B
        (z + s + U * ↑(K * (siteScale j N * 32 ^ b))) := by
  intro c z s
  by_contra! he
  have h₁ := site_rounded hA h.1 hm hf hg h.width
  have h₂ := h.2.1.trans (remote_stride hA h.1 hm hf).1
  apply emulation n y A k j B i hf z s h₁ h₂
  intro right
  obtain ⟨b, hb, hg'⟩ := he right
  obtain ⟨h₃, h₄⟩ := h.distant hA hK hk hU hh hm hf hg hb
  exact ⟨_, _, h₃, h₄, hg'⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
