import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualSpectrumSeparation
import Papers.WP.Proof.Spectral.Classical.IsolatedSpectralPoint
import Papers.WP.Proof.Spectral.Classical.GenericSelfAdjointGap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

theorem actual_complement_positive_window_resolvent
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (ht : t < 1/4) (lam : ℝ) (hl : 0 < lam) (hlt : lam ≤ t) :
    lam ∉ realSpectrum (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) := by
  intro hs
  let : TopologicalSpace.SeparableSpace (actualWindowSpace Γ hG t)ᗮ :=
    actual_complement_space_separable Γ hG t
  have hi := WP.V5.Spectral.IsolatedSpectralPointClassical.isolated_spectral_point_eigenvalue
    (actualWindowSpace Γ hG t)ᗮ
    (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ)
    (actual_complement_selfAdjoint Γ hG t) lam hs
    (actual_complement_low_spectral_point_isolated Γ hG t hnc ht lam hlt hs)
  exact actual_complement_low_not_eigenvalue Γ hG t lam hl hlt (hlt.trans_lt ht) hi

/-- FULL real-spectrum separation for the SAME actual positive-window
complement. Its zero mode remains and is controlled by the ORIGINAL beta
interval. No gap hypothesis or arbitrary spectral projector is supplied. -/
theorem actual_complement_full_gap
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (ht : t < 1/4) (β b : ℝ) (hb : 0 < b) (hβ : β ∈ Icc b (t-b)) :
    ∀ lam ∈ realSpectrum
      (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ),
      b ≤ |lam-β| := by
  intro lam hl
  by_cases hz : lam=0
  · subst lam
    rw [zero_sub,abs_neg,abs_of_nonneg (hb.le.trans hβ.1)]
    exact hβ.1
  have hn : 0 ≤ lam := actual_complement_spectrum_nonnegative Γ hG t hnc hl
  have hp : 0 < lam := lt_of_le_of_ne hn (Ne.symm hz)
  by_cases hlt : lam ≤ t
  · exact False.elim (actual_complement_positive_window_resolvent Γ hG t hnc ht lam hp hlt hl)
  · have hgt : t < lam := lt_of_not_ge hlt
    have he : b ≤ lam-β := by linarith [hβ.2]
    rw [abs_of_nonneg (hb.le.trans he)]
    exact he

/-- The original zeta/b estimate, proved from the actual residual and the
proved full complement spectrum. Zero is not silently discarded. -/
theorem actual_projection_state_error
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (ht : t < 1/4) (β b ζ : ℝ) (hb : 0 < b) (hβ : β ∈ Icc b (t-b))
    (v : (ActualOperator.laplacian Γ hG).domain)
    (hres : ‖ActualOperator.laplacian Γ hG v-(β : ℂ) • (v : ActualPDE.L2Space Γ)‖ ≤ ζ) :
    ‖(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v‖ ≤ ζ/b := by
  let W := (actualWindowSpace Γ hG t)ᗮ
  let : TopologicalSpace.SeparableSpace W := actual_complement_space_separable Γ hG t
  let q : W := ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
    projection_complement_mem Γ hG t v⟩
  have hq : q ∈ (part (ActualOperator.laplacian Γ hG) W).domain :=
    actual_complement_part_domain Γ hG t v
  have he := WP.V5.Spectral.GenericSelfAdjointGapClassical.gap_coercivity W
    (part (ActualOperator.laplacian Γ hG) W) (actual_complement_selfAdjoint Γ hG t)
    β b hb (actual_complement_full_gap Γ hG t hnc ht β b hb hβ) ⟨q,hq⟩
  change b * ‖(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v‖ ≤
    ‖((part (ActualOperator.laplacian Γ hG) W) ⟨q,hq⟩ : ActualPDE.L2Space Γ) -
      (β : ℂ) • ((v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v)‖ at he
  rw [part_apply_coe] at he
  have hc := he.trans (actual_projection_residual_norm_le Γ hG t β v)
  apply (le_div_iff₀ hb).mpr
  simpa only [mul_comm] using hc.trans hres

end WP.V5.Stage1.CriticalComplement
