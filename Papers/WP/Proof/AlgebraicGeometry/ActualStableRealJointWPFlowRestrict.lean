import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDisk

/-! Restriction of a coefficient equation to a measurable subdomain. -/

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

theorem Working.restrict {G : E → ℂ → ℂ} (h : Working x H S)
    (ht : MeasurableSet T) (hs : T ⊆ S)
    (he : ∀ᶠ y in 𝓝 x, ∀ z ∈ T, G y =ᶠ[𝓝 z] H y) : Working x G T := by
  obtain ⟨μ,hμ,h₀,hw⟩ := h
  have hm : MemLp (T.indicator (fun _ => (1 : ℂ))) ∞ (volume : Measure ℂ) :=
    (memLp_top_const _).indicator ht
  let A := hm.toLp _
  let P : Coeff →L[ℂ] Coeff := (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞ A
  refine ⟨P ∘ μ,(P.analyticAt _).comp hμ,by simp [h₀],?_⟩
  filter_upwards [hw,he] with y hy hy'
  refine ⟨fun z hz => (hy.1 z (hs hz)).congr_of_eventuallyEq (hy' z hz),?_⟩
  have hP : P (μ y) =ᵐ[volume] fun z => A z * μ y z :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞) A (μ y)
  filter_upwards [hP, hm.coeFn_toLp, hy.2] with z hp ha hz
  rw [Function.comp_apply,hp,ha]
  constructor
  · intro hu
    rw [indicator_of_mem hu,one_mul]
    have hh := hz.1 (hs hu)
    unfold dbar dz at *
    rwa [(hy' z hu).fderiv_eq]
  · intro hu
    rw [indicator_of_notMem hu,zero_mul]

end WP.Analysis.PlanarRegularity.Beltrami
