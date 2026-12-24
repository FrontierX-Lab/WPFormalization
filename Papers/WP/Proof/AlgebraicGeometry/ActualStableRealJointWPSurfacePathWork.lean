import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathPull

/-! Pasting bounded coefficients on disjoint subsets of the disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}

def Working (x : E) (H : E → ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ μ : E → Coeff, AnalyticAt ℂ μ x ∧ μ x = 0 ∧
    ∀ᶠ y in 𝓝 x, (∀ z ∈ S, ContDiffAt ℝ 1 (H y) z) ∧
      ∀ᵐ z, (z ∈ S → dbar (H y) z = μ y z * dz (H y) z) ∧ (z ∉ S → μ y z = 0)

theorem Working.empty : Working x H ∅ := by
  refine ⟨fun _ => 0,analyticAt_const,rfl,Eventually.of_forall fun _ => ?_⟩
  simp

theorem Working.combine (hs : Working x H S) (ht : Working x H T)
    (h : Disjoint S T) : Working x H (S ∪ T) := by
  obtain ⟨μ,hμ,h₀,hm⟩ := hs
  obtain ⟨ν,hν,h₁,hn⟩ := ht
  refine ⟨fun y => μ y + ν y,hμ.add hν,by simp [h₀,h₁],?_⟩
  filter_upwards [hm,hn] with y hy hy'
  refine ⟨fun z hz => hz.elim (hy.1 z) (hy'.1 z),?_⟩
  filter_upwards [hy.2,hy'.2,Lp.coeFn_add (μ y) (ν y)] with z hz hz' hsum
  rw [hsum,Pi.add_apply]
  constructor
  · rintro (hS | hT)
    · rw [hz'.2 (disjoint_left.mp h hS),add_zero,hz.1 hS]
    · rw [hz.2 (disjoint_left.mp h.symm hT),zero_add,hz'.1 hT]
  · intro he
    rw [hz.2 (fun h => he (Or.inl h)),hz'.2 (fun h => he (Or.inr h)),add_zero]

end WP.Analysis.PlanarRegularity.Beltrami
