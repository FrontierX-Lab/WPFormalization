import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier
import Mathlib.LinearAlgebra.Lagrange

/-! Continuous functional calculus with finite spectral support is the sum
of the literal finite eigenspace projections. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped BigOperators InnerProductSpace

namespace WP.V5.Spectral.HuangContinuous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The closed eigenspace at a real value for a bounded complex Hilbert operator. -/
def boundedRealEigenspace (R : E →L[ℂ] E) (t : ℝ) : Submodule ℂ E :=
  (R - algebraMap ℝ (E →L[ℂ] E) t).ker

instance boundedRealEigenspace_completeSpace (R : E →L[ℂ] E) (t : ℝ) :
    CompleteSpace (boundedRealEigenspace R t) :=
  (R - algebraMap ℝ (E →L[ℂ] E) t).isClosed_ker.completeSpace_coe

omit [CompleteSpace E] in
theorem mem_boundedRealEigenspace (R : E →L[ℂ] E) (t : ℝ) (u : E) :
    u ∈ boundedRealEigenspace R t ↔ R u = (t : ℂ) • u := by
  change R u - (t : ℂ) • u = 0 ↔ _
  exact sub_eq_zero

/-- A continuous function vanishing on the spectrum away from a single
real value gives the scalar multiple of that true eigenspace projection. -/
theorem cfc_single_spectral_support (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hD : DifferentiableAt ℝ f t)
    (hF : ∀ y ∈ spectrum ℝ R, y ≠ t → f y = 0) :
    cfc (p := IsSelfAdjoint) f R =
      (f t : ℂ) • (boundedRealEigenspace R t).starProjection := by
  let V := boundedRealEigenspace R t
  let P := V.starProjection
  let C := cfc (p := IsSelfAdjoint) f R
  have hC : IsSelfAdjoint C := cfc_predicate f R
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection V
  have hZero : (R - algebraMap ℝ (E →L[ℂ] E) t) * C = 0 := by
    have hLinear : cfc (fun y : ℝ => y - t) R = R - algebraMap ℝ _ t := by
      rw [cfc_sub (fun y : ℝ => y) (fun _ => t) R continuous_id.continuousOn
        continuous_const.continuousOn, cfc_id' ℝ R hR, cfc_const t R hR]
    change (R - algebraMap ℝ (E →L[ℂ] E) t) * cfc f R = 0
    rw [← hLinear, ← cfc_mul (fun y : ℝ => y - t) f R (by fun_prop) hf.continuousOn]
    refine (cfc_congr (g := fun _ => 0) ?_).trans (cfc_const_zero ℝ R)
    intro y hy
    by_cases he : y = t
    · simp [he]
    · simp [hF y hy he]
  have hRange (u : E) : C u ∈ V := by
    apply (mem_boundedRealEigenspace R t (C u)).mpr
    have h := congrArg (fun T : E →L[ℂ] E => T u) hZero
    change R (C u) - (t : ℂ) • C u = 0 at h
    exact sub_eq_zero.mp h
  have hPC : P * C = C := by
    ext u
    exact V.starProjection_eq_self_iff.mpr (hRange u)
  have hCP : C * P = C := by
    have h := congrArg star hPC
    simpa only [star_mul, hC.star_eq, hP.star_eq] using h
  ext u
  change C u = (f t : ℂ) • P u
  rw [← show C (P u) = C u from congrArg (fun T : E →L[ℂ] E => T u) hCP]
  exact selfAdjoint_cfc_apply_eigen R hR (P u) t
    ((mem_boundedRealEigenspace R t (P u)).mp (V.starProjection_apply_mem u)) f hf hD

/-- Only on-spectrum values of a finitely supported continuous multiplier
enter its continuous functional calculus. No full spectral resolution is needed. -/
theorem cfc_finite_spectral_support (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (s : Finset ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hD : ∀ t ∈ s, DifferentiableAt ℝ f t)
    (hF : ∀ y ∈ spectrum ℝ R, y ∉ s → f y = 0) :
    cfc (p := IsSelfAdjoint) f R =
      ∑ t ∈ s, (f t : ℂ) • (boundedRealEigenspace R t).starProjection := by
  classical
  let b (t : ℝ) := Lagrange.basis s id t
  let g (t y : ℝ) := f y * (b t).eval y
  have hg (t : ℝ) : Continuous (g t) := hf.mul (b t).continuous
  have hA (t : ℝ) (ht : t ∈ s) : (b t).eval t = 1 := by
    exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) ht
  have hB {t y : ℝ} (hne : t ≠ y) (hy : y ∈ s) : (b t).eval y = 0 := by
    exact Lagrange.eval_basis_of_ne (v := id) hne hy
  have hPart (t : ℝ) (ht : t ∈ s) :
      cfc (p := IsSelfAdjoint) (g t) R =
        (f t : ℂ) • (boundedRealEigenspace R t).starProjection := by
    have hG : g t t = f t := by simp only [g, hA t ht, mul_one]
    rw [← hG]
    apply cfc_single_spectral_support R hR t (g t) (hg t) ((hD t ht).mul (b t).differentiableAt)
    intro y hy hne
    by_cases h : y ∈ s
    · simp only [g, hB hne.symm h, mul_zero]
    · simp only [g, hF y hy h, zero_mul]
  have hP : EqOn f (∑ t ∈ s, g t) (spectrum ℝ R) := by
    intro y hy
    rw [Finset.sum_apply]
    by_cases hs : y ∈ s
    · rw [Finset.sum_eq_single y]
      · simp only [g, hA y hs, mul_one]
      · intro t _ hne
        simp only [g, hB hne hs, mul_zero]
      · exact fun h => (h hs).elim
    · simp only [g, hF y hy hs, zero_mul, Finset.sum_const_zero]
  rw [cfc_congr hP, cfc_sum g R s (fun t _ => (hg t).continuousOn)]
  exact Finset.sum_congr rfl hPart

end WP.V5.Spectral.HuangContinuous
