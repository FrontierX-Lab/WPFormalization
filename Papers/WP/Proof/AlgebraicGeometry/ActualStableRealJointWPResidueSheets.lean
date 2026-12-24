import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Locally constant sheet labels for the affine scalar jump. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}

structure Sheets (D : Set ℂ) (δ : G → ℂ → ℂ) (p : ℂ → ℂ) : Prop where
  openSet : IsOpen D
  one : ∀ z ∈ D, δ 1 z = z
  mul : ∀ g h z, δ (g * h) z = δ g (δ h z)
  inside : ∀ g z, δ g z ∈ D
  smooth : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (δ g) z
  free : ∀ z ∈ D, Injective (fun g => δ g z)
  via : ∀ z ∈ D, ∀ w ∈ D, p z = p w ↔ ∃ g, z = δ g w
  regular : ∀ z ∈ D, AnalyticAt ℂ p z ∧ deriv p z ≠ 0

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

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
