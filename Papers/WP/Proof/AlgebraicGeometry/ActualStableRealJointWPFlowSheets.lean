import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueScalar

/-! Smooth sheet labels over an arbitrary real surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Path

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → M} {J : G → ℂ → ℝ}

structure Sheets (D : Set ℂ) (δ : G → ℂ → ℂ) (p : ℂ → M) : Prop where
  openSet : IsOpen D
  one : ∀ z ∈ D, δ 1 z = z
  mul : ∀ g h z, δ (g * h) z = δ g (δ h z)
  inside : ∀ g z, δ g z ∈ D
  smooth : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (δ g) z
  free : ∀ z ∈ D, Injective (fun g => δ g z)
  via : ∀ z ∈ D, ∀ w ∈ D, p z = p w ↔ ∃ g, z = δ g w
  regular : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p z
  image : ∀ V : Set ℂ, IsOpen V → V ⊆ D → IsOpen (p '' V)
  onto : ∀ y, ∃ z ∈ D, p z = y
  injective : ∀ z ∈ D, ∃ r : ℝ, 0 < r ∧ InjOn p (ball z r)

theorem Sheets.proj (h : Sheets D δ p) (g : G) {z : ℂ} (hz : z ∈ D) :
    p (δ g z) = p z :=
  (h.via _ (h.inside g z) _ hz).mpr ⟨g, rfl⟩

theorem Sheets.label (h : Sheets D δ p) {s : Set ℂ} (hs : IsOpen s) (hd : s ⊆ D)
    (hp : InjOn p s) :
    ∃ a : ℂ → G, ∀ z ∈ D, p z ∈ p '' s →
      (∀ᶠ y in 𝓝 z, a y = a z) ∧ δ (a z)⁻¹ z ∈ s ∧ ∀ g, a (δ g z) = g * a z := by
  have he (z : ℂ) : ∃ g : G, z ∈ D → p z ∈ p '' s → δ g⁻¹ z ∈ s := by
    by_cases hz : z ∈ D ∧ p z ∈ p '' s
    · obtain ⟨hz, w, hw, he⟩ := hz
      obtain ⟨g, rfl⟩ := (h.via _ hz w (hd hw)).mp he.symm
      exact ⟨g, fun _ _ => by rw [← h.mul, inv_mul_cancel, h.one _ (hd hw)]; exact hw⟩
    exact ⟨1, fun hz' hp' => (hz ⟨hz', hp'⟩).elim⟩
  choose a ha using he
  have hu (z : ℂ) (hz : z ∈ D) (g : G) (hg : δ g⁻¹ z ∈ s) : a z = g := by
    have hy := ha z hz ⟨_, hg, h.proj _ hz⟩
    exact inv_injective (h.free _ hz (hp hy hg ((h.proj _ hz).trans (h.proj _ hz).symm)))
  refine ⟨a, fun z hz hs' => ⟨?_, ha z hz hs', fun g => ?_⟩⟩
  · filter_upwards [h.openSet.eventually_mem hz,
      (h.smooth (a z)⁻¹ z hz).continuousAt.eventually
        (hs.eventually_mem (ha z hz hs'))] with y hy h'
    exact hu y hy _ h'
  apply hu _ (h.inside g z)
  rw [mul_inv_rev, h.mul, ← h.mul g⁻¹ g, inv_mul_cancel, h.one _ hz]
  exact ha z hz hs'

theorem Sheets.local_scalar (h : Sheets D δ p)
    (hj : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (J g) z)
    (hc : ∀ g k z, z ∈ D → J (g * k) z = J g (δ k z) + J k z)
    {s : Set ℂ} (hs : IsOpen s) (hd : s ⊆ D) (hp : InjOn p s) :
    ∃ f : ℂ → ℝ, ∀ z ∈ D, p z ∈ p '' s →
      ContDiffAt ℝ ∞ f z ∧ ∀ g, f (δ g z) = J g z + f z := by
  obtain ⟨a, ha⟩ := h.label hs hd hp
  refine ⟨fun z => J (a z) (δ (a z)⁻¹ z), fun z hz h' => ?_⟩
  obtain ⟨hl, _, he⟩ := ha z hz h'
  constructor
  · apply ((hj (a z) _ (h.inside (a z)⁻¹ z)).comp z
      (h.smooth (a z)⁻¹ z hz)).congr_of_eventuallyEq
    filter_upwards [hl] with y hy
    simp only [comp_apply, hy]
  intro g
  dsimp only
  rw [he g, mul_inv_rev, h.mul, ← h.mul g⁻¹ g, inv_mul_cancel, h.one _ hz,
    hc _ _ _ (h.inside _ _), ← h.mul, mul_inv_cancel, h.one _ hz]


end Surface.Path
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
