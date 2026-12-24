import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneVerticalPartial

/-! Uniform holomorphic units and nonvanishing on compact fibre subdisks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

open Metric

omit [NormedSpace ℂ E] in
theorem along_compact {K : Set ℂ} (hK : IsCompact K) (P : E × ℂ → Prop)
    (h : ∀ z ∈ K, ∀ᶠ w in 𝓝 (x, z), P w) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, P (y, z) := by
  have ht : ∀ u ∈ ({x} : Set E) ×ˢ K, ∀ᶠ w in 𝓝 u, P w := by
    rintro ⟨y, z⟩ ⟨h₁, h₂⟩
    obtain rfl : y = x := h₁
    exact h z h₂
  rw [← eventually_nhdsSet_iff_forall, isCompact_singleton.nhdsSet_prod_eq hK,
    nhdsSet_singleton, eventually_prod_iff] at ht
  obtain ⟨_, ha, _, hb, he⟩ := ht
  filter_upwards [ha] with y hy z hz
  exact he hy (subset_of_mem_nhdsSet hb hz)

theorem unit_along_compact {K : Set ℂ} (hK : IsCompact K)
    (hf : ∀ z ∈ K, AnalyticAt ℂ f (x, z)) (hn : ∀ z ∈ K, f (x, z) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, AnalyticAt ℂ f (y, z) ∧ f (y, z) ≠ 0 := by
  apply along_compact hK (fun w => AnalyticAt ℂ f w ∧ f w ≠ 0)
  intro z hz
  have h := hf z hz
  exact h.eventually_analyticAt.and (h.continuousAt.eventually_ne (hn z hz))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
