import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiRadialLimit

/-! Radial matching is preserved when testing against compactly supported functions. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

def Matches (f : ℂ → ℂ) : Prop :=
  (∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ θ : ℝ,
    ‖f (ray r θ)‖ ≤ C ∧ ‖f (ray r⁻¹ θ)‖ ≤ C) ∧
  ∀ θ : ℝ, Tendsto (fun r : ℝ => f (ray r θ) - f (ray r⁻¹ θ)) (𝓝[<] 1) (𝓝 0)

variable {f : ℂ → ℂ}

theorem Matches.factored (hf : Matches f) (θ : ℝ) {g k : ℝ → ℂ} {c : ℂ}
    (hg : Tendsto g (𝓝[<] 1) (𝓝 c)) (hk : Tendsto k (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun r : ℝ => f (ray r θ) * g r - f (ray r⁻¹ θ) * k r) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨⟨C, hC⟩, h⟩ := hf
  have h₁ := (h θ).mul hg
  rw [zero_mul] at h₁
  have h₂ := hg.sub hk
  rw [sub_self] at h₂
  have h₃ := h₂.zero_mul_isBoundedUnder_le (g := fun r : ℝ => f (ray r⁻¹ θ))
    ⟨C, hC.mono (fun r hr => (hr θ).2)⟩
  have ht := h₁.add h₃
  rw [add_zero] at ht
  exact ht.congr (fun _ => by ring)

theorem Matches.mul (hf : Matches f) {g : ℂ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) : Matches (fun z => f z * g z) := by
  constructor
  · obtain ⟨C, hC⟩ := hf.1
    obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hg
    refine ⟨C * D, ?_⟩
    filter_upwards [hC] with r hr
    intro θ
    rw [norm_mul, norm_mul]
    exact ⟨mul_le_mul (hr θ).1 (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hr θ).1),
      mul_le_mul (hr θ).2 (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hr θ).2)⟩
  intro θ
  have hu : Continuous (fun r => g (ray r θ)) := hg.comp (continuous_id.smul continuous_const)
  exact hf.factored θ (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hu.tendsto 1).comp towards_one)

theorem Matches.weighted (hf : Matches f) (θ : ℝ) :
    Tendsto (fun r : ℝ => r • f (ray r θ) - r⁻¹ • f (ray r⁻¹ θ)) (𝓝[<] 1) (𝓝 0) := by
  have h := hf.factored θ ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
    ((continuous_ofReal.tendsto 1).comp towards_one)
  apply h.congr
  intro r
  simp only [Function.comp_apply, real_smul, mul_comm]

end WP.Analysis.PlanarRegularity.Beltrami
