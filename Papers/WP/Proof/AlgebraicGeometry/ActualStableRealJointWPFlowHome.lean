import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowSmall

/-! Inverting a small perturbation of the identity with uniform control. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable [NormedSpace ℝ E]
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


theorem small_homeomorphism {g : ℂ → ℂ} (hg : LipschitzWith (1 / 2) g) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g z) ∧ AntilipschitzWith 2 e := by
  let k : ℝ≥0 := 1 / 2
  have hk : k < 1 := by norm_num [k]
  let f := fun z => z + g z
  have hAnti : AntilipschitzWith 2 f := AntilipschitzWith.of_le_mul_dist fun x y => by
    have he : x - y = (f x - f y) + (g y - g x) := by dsimp [f]; abel
    have ht : dist x y ≤ dist (f x) (f y) + dist (g x) (g y) := by
      rw [dist_eq_norm, he, dist_eq_norm, dist_comm (g x), dist_eq_norm]
      exact norm_add_le _ _
    have hb := hg.dist_le_mul x y
    norm_num at hb ⊢
    linarith
  have hSurj : Function.Surjective f := by
    intro y
    let T (x : ℂ) := y - g x
    have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul fun x z => by
      have he : T x - T z = g z - g x := by dsimp [T]; abel
      simpa only [dist_eq_norm, he, norm_sub_rev (g z) (g x)] using hg.dist_le_mul x z⟩
    let x := ContractingWith.fixedPoint T hT
    have hx : y - g x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  let e := (hAnti.isEmbedding (continuous_id.add hg.continuous)).toHomeomorphOfSurjective hSurj
  exact ⟨e, fun _ => rfl, hAnti⟩

theorem compact_homeomorphism (f : E → ℂ → ℂ) (ht : IsCompact T)
    (hc : ∀ t ∈ T, ContDiffAt ℝ 1 (Function.uncurry f) (x, t))
    (h₀ : ∀ t, f x t = t) (hs : ∀ y t, t ∉ T → f y t = t) :
    ∃ e : E → ℂ ≃ₜ ℂ, ∀ᶠ y in 𝓝 x, (∀ t, e y t = f y t) ∧ AntilipschitzWith 2 (e y) := by
  classical
  let g := fun y t => f y t - t
  have h : ∀ᶠ y in 𝓝 x, LipschitzWith (1 / 2) (g y) := by
    apply small_derivative ht
    · exact fun t ht' => (hc t ht').sub contDiffAt_snd
    · exact funext fun u => sub_eq_zero.mpr (h₀ u)
    · exact fun y t ht' => sub_eq_zero.mpr (hs y t ht')
  choose e he using fun y => show ∃ e : ℂ ≃ₜ ℂ, LipschitzWith (1 / 2) (g y) →
      (∀ t, e t = f y t) ∧ AntilipschitzWith 2 e from by
    by_cases hy : LipschitzWith (1 / 2) (g y)
    · obtain ⟨e, hf, he⟩ := small_homeomorphism hy
      exact ⟨e, fun _ => ⟨fun t => by simp [hf, g], he⟩⟩
    exact ⟨Homeomorph.refl ℂ, fun h' => (hy h').elim⟩
  exact ⟨e, h.mono he⟩

end WP.Analysis.PlanarRegularity.Beltrami
