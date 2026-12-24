import Papers.WP.Proof.Geometry.OriginalEndpointNetwork.Scale
import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Counting

noncomputable section
universe u v
namespace WP.V5.Stage1.ActualEndpoint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set
open WP.V5.Stage1.ConnectedCollar

/-- Literal source endpoint comparison on the actual COMPLETE source
surface. Both crossing separations are genuinely proved from its embedded
collars; the statement does not assume a global segment inequality. -/
theorem actual_complete_endpoint_comparison (B : BorderedGeometry.{u, v})
    (hcomplete : B.surface.domain = univ) (γ δ : B.curves.Primitive)
    (hγ : SimpleTrace B γ) (hδ : SimpleTrace B δ) (hne : γ ≠ δ)
    (L : ℝ) (hL : 0 < L) (hγL : B.curves.length γ ≤ L) (hδL : B.curves.length δ ≤ L)
    (s₁ s₂ t₁ t₂ : ℝ)
    (_hs₁ : s₁ ∈ Ico 0 (B.curves.length γ)) (_hs₂ : s₂ ∈ Ico 0 (B.curves.length γ))
    (_ht₁ : t₁ ∈ Ico 0 (B.curves.length δ)) (_ht₂ : t₂ ∈ Ico 0 (B.curves.length δ))
    (hs : s₁ ≠ s₂) (ht : t₁ ≠ t₂)
    (he₁ : curveParam B γ s₁ = curveParam B δ t₁)
    (he₂ : curveParam B γ s₂ = curveParam B δ t₂) :
    2*segmentScale L ≤ |s₁-s₂|+|t₁-t₂| := by
  have hγ₁ : curveParam B γ s₁ ∈ B.curves.trace δ := by
    rw [he₁]
    exact Set.mem_image_of_mem _ (mem_range_self t₁)
  have hγ₂ : curveParam B γ s₂ ∈ B.curves.trace δ := by
    rw [he₂]
    exact Set.mem_image_of_mem _ (mem_range_self t₂)
  have hδ₁ : curveParam B δ t₁ ∈ B.curves.trace γ := by
    rw [←he₁]
    exact Set.mem_image_of_mem _ (mem_range_self s₁)
  have hδ₂ : curveParam B δ t₂ ∈ B.curves.trace γ := by
    rw [←he₂]
    exact Set.mem_image_of_mem _ (mem_range_self s₂)
  have hS := crossing_parameters_separated B hcomplete δ γ hδ hne.symm L hδL
    s₁ s₂ hγ₁ hγ₂ hs
  have hT := crossing_parameters_separated B hcomplete γ δ hγ hne L hγL
    t₁ t₂ hδ₁ hδ₂ ht
  rw [standard_width_eq_segmentScale L hL] at hS hT
  linarith

end WP.V5.Stage1.ActualEndpoint
