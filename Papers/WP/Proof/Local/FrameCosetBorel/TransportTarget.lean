import Papers.WP.Proof.Local.FrameCosetBorel.Representative
import Papers.WP.Proof.Local.FrameRight.Modular

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- TYPE-ONLY ordinary candidate, NOT inhabited and NOT an added axiom.
Biringer--Tamuz Th1.4/5.2, via the actual Borel coset/Dirichlet parametrization.
Nonnegative extended tests include infinite integrals by monotone extension.
The original group, Haar normalization and actual FD are fixed throughout. -/
def ActualIRSFrameTransportTarget : Prop :=
  ∀ η : Measure SurfaceGroup, IsProbabilityMeasure η →
    (∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η) →
    ∀ F : SurfaceGroup × PSL2 → ℝ≥0∞, Measurable F →
      (∀ (Γ : SurfaceGroup) (a : Deck Γ) (g : PSL2), F (Γ,(a : PSL2)*g)=F (Γ,g)) →
    (∫⁻ Γ, ∫⁻ g in frameFundamentalSet Γ, F (Γ,g) ∂modelFrameHaar ∂η)=
      ∫⁻ Γ, ∫⁻ g in frameFundamentalSet Γ, F (reframedSurface Γ g,g⁻¹) ∂modelFrameHaar ∂η

end WP.V5.Local.FrameCoset
