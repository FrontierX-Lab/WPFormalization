import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMatching
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal

section Normed
universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem injective_of_norm_sub_id_lt_one (M : V →L[ℂ] V)
    (hM : ‖M - ContinuousLinearMap.id ℂ V‖ < 1) : Function.Injective M := by
  intro x y hxy
  by_contra hne
  have hz : M (x-y) = 0 := by simp only [map_sub,hxy,sub_self]
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle : ‖x-y‖ ≤ ‖M - ContinuousLinearMap.id ℂ V‖ * ‖x-y‖ := by
    calc
      ‖x-y‖ = ‖(M - ContinuousLinearMap.id ℂ V) (x-y)‖ := by
        simp only [sub_apply,ContinuousLinearMap.id_apply,hz,
          zero_sub,norm_neg]
      _ ≤ ‖M - ContinuousLinearMap.id ℂ V‖ * ‖x-y‖ :=
        (M - ContinuousLinearMap.id ℂ V).le_opNorm (x-y)
  exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hp)

end Normed

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ)
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- Actual L2 inner products with observation vectors, in the Euclidean
coefficient norm of the source (not the function space's sup norm).
Mathlib's inner product is linear in the second entry. -/
def actualCuspObservation {k : ℕ} (h : Fin k → ActualPDE.L2Space Γ) :
    ActualPDE.L2Space Γ →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℂ (h i)))

@[simp] theorem actualCuspObservation_apply {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ) (v : ActualPDE.L2Space Γ) (i : Fin k) :
    actualCuspObservation Γ h v i = inner ℂ (h i) v := rfl

theorem actualCuspObservation_norm_le_one {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h) :
    ‖actualCuspObservation Γ h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hb := ho.sum_inner_products_le (s := Finset.univ) v
  have he : ‖actualCuspObservation Γ h v‖^2 = ∑ i, ‖inner ℂ (h i) v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  nlinarith [norm_nonneg (actualCuspObservation Γ h v),norm_nonneg v]

theorem actualCuspObservation_zero_on_cuspidal {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ)
    (hh : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (v : ActualPDE.L2Space Γ) (hv : v ∈ Cusps.cuspidalSubspace C) :
    actualCuspObservation Γ h v = 0 := by
  ext i
  exact Submodule.inner_left_of_mem_orthogonal hv (hh i)

/-- Deterministic final implication in the source cusp-average argument.
The observation injectivity is a preceding OWN conclusion, not source data. -/
theorem cuspidal_window_zero_of_observation_injective (t : ℝ) {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ)
    (hh : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (hT : Function.Injective
      ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL)) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 := by
  apply cuspidal_window_zero_of_eigenspaces_bot Γ C hG t
  intro e hp ht
  apply le_antisymm _ bot_le
  intro v hv
  change v = 0
  have hw : v ∈ actualWindowSpace Γ hG t :=
    eigenspace_le_actualWindowSpace Γ hG t e hp ht hv.1
  have hz : (⟨v,hw⟩ : actualWindowSpace Γ hG t) = 0 := by
    apply hT
    change actualCuspObservation Γ h v = actualCuspObservation Γ h 0
    rw [map_zero]
    exact actualCuspObservation_zero_on_cuspidal Γ C h hh v hv.2
  exact congrArg Subtype.val hz

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- A near-identity projected trial readout is injective on the entire
literal spectral window if the trial dimension is exact. -/
theorem observation_injective_of_near_identity (t : ℝ) {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ)
    (F : EuclideanSpace ℂ (Fin k) →L[ℂ] actualWindowSpace Γ hG t)
    (hdim : Module.finrank ℂ (actualWindowSpace Γ hG t) = k)
    (hnear : ‖((actualCuspObservation Γ h).comp
      (actualWindowSpace Γ hG t).subtypeL).comp F -
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ < 1) :
    Function.Injective ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL) := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) :=
    actualWindowSpace_finite Γ hG t
  let T := (actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL
  have hinj : Function.Injective (T.comp F) :=
    injective_of_norm_sub_id_lt_one (T.comp F) hnear
  have hFinj : Function.Injective F := fun _ _ he => hinj (congrArg T he)
  have hdim' : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) =
      Module.finrank ℂ (actualWindowSpace Γ hG t) := by
    rw [finrank_euclideanSpace_fin,hdim]
  have hFsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
      (f := F.toLinearMap)).mp hFinj
  intro u v huv
  obtain ⟨a,rfl⟩ := hFsurj u
  obtain ⟨b,rfl⟩ := hFsurj v
  exact congrArg F (hinj huv)

/-- The finite-dimensional exclusion step for the original cusp counts. -/
theorem cuspidal_window_zero_of_near_identity (t : ℝ) {k : ℕ}
    (h : Fin k → ActualPDE.L2Space Γ)
    (hh : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (F : EuclideanSpace ℂ (Fin k) →L[ℂ] actualWindowSpace Γ hG t)
    (hdim : Module.finrank ℂ (actualWindowSpace Γ hG t) = k)
    (hnear : ‖((actualCuspObservation Γ h).comp
      (actualWindowSpace Γ hG t).subtypeL).comp F -
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ < 1) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 :=
  cuspidal_window_zero_of_observation_injective Γ C hG t h hh
    (observation_injective_of_near_identity Γ hG t h F hdim hnear)

end WP.V5.Stage1.CriticalMatching
