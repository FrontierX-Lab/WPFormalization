import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualProjectionError
import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ProjectedTrialObservation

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

omit [FiniteDimensional ℂ (actualWindowSpace Γ hG t)] in
theorem actual_finite_area_complement_selfAdjoint :
    IsSelfAdjoint (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := actualWindowSpace_finite Γ hG t
  exact actual_complement_selfAdjoint Γ hG t

omit [FiniteDimensional ℂ (actualWindowSpace Γ hG t)] in
theorem actual_finite_area_complement_full_gap
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (ht : t < 1/4) (β b : ℝ) (hb : 0 < b) (hβ : β ∈ Icc b (t-b)) :
    ∀ lam ∈ realSpectrum
      (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ),
      b ≤ |lam-β| := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := actualWindowSpace_finite Γ hG t
  exact actual_complement_full_gap Γ hG t hnc ht β b hb hβ

theorem actual_trial_projection_errors
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) (ht : t < 1/4)
    (b ζ : ℝ) (hb : 0 < b) {k : ℕ} (β : Fin k → ℝ)
    (hβ : ∀ i, β i ∈ Icc b (t-b)) (f : Fin k → (ActualOperator.laplacian Γ hG).domain)
    (hres : ∀ i, ‖ActualOperator.laplacian Γ hG (f i) -
      (β i : ℂ) • (f i : ActualPDE.L2Space Γ)‖ ≤ ζ) :
    ∀ i, ‖actualWindowProjection Γ hG t (f i)-(f i : ActualPDE.L2Space Γ)‖ ≤ ζ/b := by
  intro i
  rw [norm_sub_rev]
  exact actual_projection_state_error Γ hG t hnc ht (β i) b ζ hb (hβ i) (f i) (hres i)

/-- The literal source sqrt(k)*zeta/b bound now consumes actual operator
residuals, rather than an assumed projection-error conclusion. -/
theorem actual_observation_zeta_over_b
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) (ht : t < 1/4)
    (b ζ : ℝ) (hb : 0 < b) (hζ : 0 ≤ ζ) {k : ℕ} (β : Fin k → ℝ)
    (hβ : ∀ i, β i ∈ Icc b (t-b)) (f : Fin k → (ActualOperator.laplacian Γ hG).domain)
    (hres : ∀ i, ‖ActualOperator.laplacian Γ hG (f i) -
      (β i : ℂ) • (f i : ActualPDE.L2Space Γ)‖ ≤ ζ)
    (h : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h)
    (hobs : ∀ i j, inner ℂ (h i) (f j : ActualPDE.L2Space Γ) = if i=j then 1 else 0) :
    ‖((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
      (actualProjectedTrialMap Γ hG t (fun i => (f i : ActualPDE.L2Space Γ))) -
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt k * (ζ/b) :=
  observation_projected_trial_error_bound Γ hG t h (fun i => (f i : ActualPDE.L2Space Γ))
    ho hobs (ζ/b) (div_nonneg hζ hb.le)
    (actual_trial_projection_errors Γ hG t hnc ht b ζ hb β hβ f hres)

theorem actual_observation_injective_of_residuals
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) (ht : t < 1/4)
    (b ζ : ℝ) (hb : 0 < b) (hζ : 0 ≤ ζ) {k : ℕ} (β : Fin k → ℝ)
    (hβ : ∀ i, β i ∈ Icc b (t-b)) (f : Fin k → (ActualOperator.laplacian Γ hG).domain)
    (hres : ∀ i, ‖ActualOperator.laplacian Γ hG (f i) -
      (β i : ℂ) • (f i : ActualPDE.L2Space Γ)‖ ≤ ζ)
    (h : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h)
    (hobs : ∀ i j, inner ℂ (h i) (f j : ActualPDE.L2Space Γ) = if i=j then 1 else 0)
    (hdim : Module.finrank ℂ (actualWindowSpace Γ hG t) = k)
    (hsmall : Real.sqrt k * (ζ/b) < 1) :
    Function.Injective ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL) := by
  let F := actualProjectedTrialMap Γ hG t (fun i => (f i : ActualPDE.L2Space Γ))
  let T := (actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL
  have hinj : Function.Injective (T.comp F) := injective_of_norm_sub_id_lt_one (T.comp F)
    ((actual_observation_zeta_over_b Γ hG t hnc ht b ζ hb hζ β hβ f hres h ho hobs).trans_lt hsmall)
  have hFinj : Function.Injective F := fun _ _ he => hinj (congrArg T he)
  have hdim' : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) =
      Module.finrank ℂ (actualWindowSpace Γ hG t) := by rw [finrank_euclideanSpace_fin,hdim]
  have hFsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim' (f := F.toLinearMap)).mp hFinj
  intro u v huv
  obtain ⟨a,rfl⟩ := hFsurj u
  obtain ⟨b,rfl⟩ := hFsurj v
  exact congrArg F (hinj huv)

theorem actual_cuspidal_window_zero_of_residuals
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) (ht : t < 1/4)
    (b ζ : ℝ) (hb : 0 < b) (hζ : 0 ≤ ζ) {k : ℕ} (β : Fin k → ℝ)
    (hβ : ∀ i, β i ∈ Icc b (t-b)) (f : Fin k → (ActualOperator.laplacian Γ hG).domain)
    (hres : ∀ i, ‖ActualOperator.laplacian Γ hG (f i) -
      (β i : ℂ) • (f i : ActualPDE.L2Space Γ)‖ ≤ ζ)
    (C : Cusps.CuspAtlas Γ) (h : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h)
    (hcusp : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (hobs : ∀ i j, inner ℂ (h i) (f j : ActualPDE.L2Space Γ) = if i=j then 1 else 0)
    (hdim : Module.finrank ℂ (actualWindowSpace Γ hG t) = k)
    (hsmall : Real.sqrt k * (ζ/b) < 1) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 :=
  cuspidal_window_zero_of_observation_injective Γ C hG t h hcusp
    (actual_observation_injective_of_residuals Γ hG t hnc ht b ζ hb hζ β hβ f hres h ho hobs hdim hsmall)

end WP.V5.Stage1.CriticalComplement
