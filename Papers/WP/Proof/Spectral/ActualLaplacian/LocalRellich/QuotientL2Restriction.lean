import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! Restrict the literal quotient mass to any chosen measured region. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The same L² class on the same quotient with its measure restricted to a region. -/
def quotientL2Restrict (K : Set (ActualPDE.Surface Γ)) :
    H Γ →L[ℂ] Lp ℂ 2 ((ActualPDE.surfaceArea Γ).restrict K) := by
  let F (f : H Γ) : Lp ℂ 2 ((ActualPDE.surfaceArea Γ).restrict K) :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f
  have hF (f : H Γ) : (F f : ActualPDE.Surface Γ → ℂ) =ᵐ[(ActualPDE.surfaceArea Γ).restrict K] f :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).coeFn_toLp
  let L : H Γ →ₗ[ℂ] Lp ℂ 2 ((ActualPDE.surfaceArea Γ).restrict K) :=
    { toFun := F
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g, Lp.coeFn_add (F f) (F g),
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x hfg hf hg hadd hAdd
        rw [hfg, hAdd, hadd, Pi.add_apply, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f),
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hcf hf hsmul hSMul
        change F (c • f) x = (c • F f) x
        rw [hcf, hSMul, hsmul, Pi.smul_apply, Pi.smul_apply, hf] }
  refine L.mkContinuous 1 fun f ↦ ?_
  change ‖F f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hF f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Restriction is computed by restricting the actual original representative
and taking its L² class for the restricted area measure. -/
theorem quotientL2Restrict_toLp (K : Set (ActualPDE.Surface Γ)) {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    quotientL2Restrict Γ K (hf.toLp f) =
      (hf.mono_measure Measure.restrict_le_self).toLp f := by
  apply Lp.ext
  change (((Lp.memLp (hf.toLp f)).mono_measure Measure.restrict_le_self).toLp (hf.toLp f) :
      ActualPDE.Surface Γ → ℂ) =ᵐ[(ActualPDE.surfaceArea Γ).restrict K]
    (hf.mono_measure Measure.restrict_le_self).toLp f
  have hOld : (hf.toLp f : ActualPDE.Surface Γ → ℂ) =ᵐ[(ActualPDE.surfaceArea Γ).restrict K] f :=
    ae_restrict_of_ae hf.coeFn_toLp
  have hNew : (hf.mono_measure (Measure.restrict_le_self (s := K))).toLp f
      =ᵐ[(ActualPDE.surfaceArea Γ).restrict K] f :=
    (hf.mono_measure Measure.restrict_le_self).coeFn_toLp
  exact (((Lp.memLp (hf.toLp f)).mono_measure Measure.restrict_le_self).coeFn_toLp).trans
    (hOld.trans hNew.symm)

/-- The squared norm is exactly the original mass integrated on the region. -/
theorem quotientL2Restrict_norm_sq (K : Set (ActualPDE.Surface Γ)) (u : H Γ) :
    ‖quotientL2Restrict Γ K u‖ ^ 2 =
      ∫ p in K, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  have he := quotientL2Restrict_toLp Γ K (Lp.memLp u)
  rw [Lp.toLp_coeFn] at he
  rw [he, complexLp_norm_sq_eq_integral]

/-- The squared norm agrees with multiplication by the actual region indicator
on the original, unrestricted surface L² space. -/
theorem quotientL2Restrict_norm_sq_eq_indicator (K : Set (ActualPDE.Surface Γ))
    (hK : MeasurableSet K) (u : H Γ) :
    ‖quotientL2Restrict Γ K u‖ ^ 2 =
      ‖((Lp.memLp u).indicator hK).toLp (K.indicator u)‖ ^ 2 := by
  rw [quotientL2Restrict_norm_sq, complexLp_norm_sq_eq_integral, ← integral_indicator hK]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change K.indicator (fun p ↦ ‖u p‖ ^ 2) x = ‖K.indicator (u : ActualPDE.Surface Γ → ℂ) x‖ ^ 2
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_pow (by norm_num)]

end WP.V5.Task2.CriticalMoving.ActualOperator
