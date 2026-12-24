import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryArea
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainArea
import Papers.WP.Proof.Geometry.MargulisFrame

/-! The original elementary-monodromy alternative of Appendix X.5.
The area and frontier are measured on the original domain downstairs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (Ω : Set (OrbitSurface Γ)) (x : ℍ)

local notation "H" => componentGroup Γ Ω x
local notation "W" => connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
local notation "A" => OrbitSurface.projection H '' W

local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ Ω x)
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ Ω x)

/-- On an original domain with trivial or infinite cyclic genuine
monodromy, its whole physical area is at most its original perimeter.
Both signs of the parabolic trace and both sides of the actual hyperbolic
waist are covered. -/
theorem actual_original_elementary_area_le_frontier [PathConnectedSpace Ω]
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection Γ x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area Γ Ω ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤)
    (hElementary : IsCyclic H) :
    OrbitSurface.area Γ Ω ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  have hMeasA : MeasurableSet A := component_quotient_image_measurableSet Γ Ω hΩ.measurableSet x hx
  have hArea := component_area_eq_region Γ Ω hΩ.measurableSet x hx
  have hFinA : OrbitSurface.area H A ≠ ⊤ := hArea.symm ▸ hFinite
  have hLiftLocal (K : Set ℍ) (hK : IsCompact K) :
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier (OrbitSurface.projection H ⁻¹' A) ∩ K) < ⊤ := by
    rw [← (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection H) A, original_domain_lift_frontier_preimage Γ Ω x]
    have hF := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ) Ω
    have hm := original_domain_upstairs_frontier_subset Γ Ω hΩ x
    rw [hF] at hm
    exact (measure_mono (inter_subset_inter_left K hm)).trans_lt (hLocal K hK)
  have hBound : OrbitSurface.area H A ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) := by
    obtain ⟨g, hG'⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).mp hElementary
    have hG : H = Subgroup.zpowers g := hG'.symm
    by_cases hg : g = 1
    · have hBot : H = ⊥ := by simpa only [hg, Subgroup.zpowers_one_eq_bot] using hG
      exact actual_hyperbolic_plane_area_le_frontier H hBot A hMeasA hFinA hLiftLocal
    · have hgH : g ∈ H := hG.symm ▸ Subgroup.mem_zpowers g
      rcases (abs_trace_ge_two_of_mem H g hgH).eq_or_lt with hPar | hHyp
      · exact actual_parabolic_cylinder_area_le_frontier H g hG hg hPar.symm A hMeasA hFinA hLiftLocal
      · exact actual_hyperbolic_cylinder_area_le_frontier H g hHyp hG A hMeasA hFinA hLiftLocal
  rw [← hArea]
  exact hBound.trans (original_domain_lift_frontier_le Γ Ω x hΩ hNear)

end WP.V5.Local.ConformalWitness.AnchoredHull
