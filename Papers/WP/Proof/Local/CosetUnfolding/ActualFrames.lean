import Papers.WP.Proof.Local.CosetUnfolding.Integral
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface
import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates

/-! The generic proved unfolding theorem on the SAME actual ambient PSL
subgroup, fixed Haar formula and fixed physical frame domains. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Function
open scoped Pointwise ENNReal
namespace WP.V5.Local.CosetUnfolding
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
variable (FH : FixedFrameHaarGeometry) (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
include FH

theorem subgroup_frame_fundamental :
    IsFundamentalDomain H (frameFundamentalSet (subgroupSurface Gamma H)) modelFrameHaar := by
  have hsem (a : Deck (subgroupSurface Gamma H)) :
      Function.Semiconj (id : PSL2 → PSL2) ((subgroupDeckEquiv Gamma H).symm a • ·) (a • ·) := by
    intro x
    have hv : ((((subgroupDeckEquiv Gamma H).symm a : H) : Deck Gamma) : PSL2) = (a : PSL2) := by
      calc
        _ = (subgroupDeckEquiv Gamma H ((subgroupDeckEquiv Gamma H).symm a) : PSL2) :=
          (subgroupDeckEquiv_val Gamma H _).symm
        _ = _ := congrArg (fun b : Deck (subgroupSurface Gamma H) => (b : PSL2))
          ((subgroupDeckEquiv Gamma H).apply_symm_apply a)
    change (((((subgroupDeckEquiv Gamma H).symm a : H) : Deck Gamma) : PSL2)*x) = (a : PSL2)*x
    exact congrArg (fun b : PSL2 => b*x) hv
  simpa only [preimage_id] using
    (FH.fundamental (subgroupSurface Gamma H)).preimage_of_equiv
      (MeasurePreserving.id modelFrameHaar).quasiMeasurePreserving
      (subgroupDeckEquiv Gamma H).symm.bijective hsem

/-- The actual oriented-frame coset identity. The actual subgroup quotient is
allowed infinite area, including the complete funnel cover of a finite core.
No finite-area QuotientSurface is assigned to that cover. -/
theorem actual_frame_coset_unfolding (F : PSL2 → ℝ≥0∞) (hMeas : Measurable F)
    (hInv : ∀ (a : H) (x : PSL2), F (((a : Deck Gamma) : PSL2)*x) = F x) :
    (∫⁻ x in frameFundamentalSet Gamma,
      ∑' q : Deck Gamma ⧸ H, F ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar) =
        ∫⁻ x in frameFundamentalSet (subgroupSurface Gamma H), F x ∂modelFrameHaar := by
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let : SMulInvariantMeasure (Deck Gamma) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  exact lintegral_tsum_coset_unfolding H (FH.fundamental Gamma)
    (subgroup_frame_fundamental FH Gamma H) F hMeas hInv


/-- Literal quotient-frame integral on the actual subgroup cover. This uses
its fixed area/angle frame measure, including when its mass is infinite. -/
theorem actual_quotient_frame_coset_unfolding
    (F : FrameBundle (subgroupSurface Gamma H) → ℝ≥0∞) (hMeas : Measurable F) :
    (∫⁻ x in frameFundamentalSet Gamma,
      ∑' q : Deck Gamma ⧸ H,
        F (frameProjection (subgroupSurface Gamma H) ((q.out : PSL2)⁻¹*x)) ∂modelFrameHaar) =
          ∫⁻ z, F z ∂frameMeasure (subgroupSurface Gamma H) := by
  rw [frameMeasure_eq_restricted_modelHaar,lintegral_map hMeas
    (continuous_frameProjection (subgroupSurface Gamma H)).measurable]
  apply actual_frame_coset_unfolding FH Gamma H _
    (hMeas.comp (continuous_frameProjection (subgroupSurface Gamma H)).measurable)
  intro a x
  apply congrArg F
  apply Quotient.sound
  exact MulAction.mem_orbit_iff.mpr ⟨subgroupDeckEquiv Gamma H a,rfl⟩

end WP.V5.Local.CosetUnfolding
