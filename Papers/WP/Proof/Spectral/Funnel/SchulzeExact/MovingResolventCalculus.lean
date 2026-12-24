import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ShiftedInverseTestContinuity
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralResolventCalculus

/-! Matrix coefficients of the actual resolvent determine coefficients of
its positive shifted inverse on the common compact spectral interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal InnerProductSpace CStarAlgebra

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The exact negative inverse of the original graph coincides with the
real continuous calculus of its positive shifted inverse at the scalar test. -/
theorem partial_negative_resolvent_eq_real_shifted_cfc
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ InverseSpectrumInterval)
    (hShift : ∀ y : V, ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ + R y = y)
    (a : ℝ≥0) (hRes : IsResolventAt A (-((1 + (a : ℝ) : ℝ) : ℂ))) :
    partialResolvent A (-((1 + (a : ℝ) : ℝ) : ℂ)) =
      cfcHom hR ((shiftedInverseTest a).comp ⟨fun x => ⟨x.val,hRange x.property⟩,
        continuous_subtype_val.subtype_mk _⟩) := by
  let k (r : ℝ) := 1 + (a : ℝ) * r
  have hk : Continuous k := continuous_const.add (continuous_const.mul continuous_id)
  have hkNZ (r : ℝ) (hr : r ∈ spectrum ℝ R) : k r ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.property (hRange hr).1))
  have hkInv : ContinuousOn (fun r => (k r)⁻¹) (spectrum ℝ R) := hk.continuousOn.inv₀ hkNZ
  have hf : ContinuousOn (fun r => r / k r) (spectrum ℝ R) :=
    continuousOn_id.div hk.continuousOn hkNZ
  let B := cfc (fun r => (k r)⁻¹) R
  have hkR : cfc k R = 1 + (a : ℝ) • R := by
    rw [show k = (fun r : ℝ => 1 + (a : ℝ) * r) from rfl,
      cfc_const_add (1 : ℝ) (fun r : ℝ => (a : ℝ) * r) R
        (continuousOn_id.const_mul _) hR, map_one,
      cfc_const_mul_id _ _ hR]
  have hKB : (1 + (a : ℝ) • R) * B = 1 := by
    rw [← hkR, show B = cfc (fun r => (k r)⁻¹) R from rfl,
      ← cfc_mul _ _ _ hk.continuousOn hkInv, ← cfc_one ℝ R]
    exact cfc_congr fun r hr => mul_inv_cancel₀ (hkNZ r hr)
  have hRB : R * B = cfc (fun r => r / k r) R := by
    calc
      R * B = cfc (fun r : ℝ => r) R * cfc (fun r => (k r)⁻¹) R := by
        rw [cfc_id' ℝ R hR]
      _ = _ := by
        simpa only [div_eq_mul_inv] using
          (cfc_mul (fun r : ℝ => r) (fun r : ℝ => (k r)⁻¹) R continuousOn_id hkInv).symm
  have hCalc : cfc (fun r => r / k r) R =
      cfcHom hR ((shiftedInverseTest a).comp ⟨fun x => ⟨x.val,hRange x.property⟩,
        continuous_subtype_val.subtype_mk _⟩) := by
    rw [cfc_apply _ R hR hf]
    congr 1
  rw [← hCalc, ← hRB]
  ext y
  have hBy : B y + (a : ℝ) • R (B y) = y := by
    have h := congrArg (fun T : V →L[ℂ] V => T y) hKB
    exact h
  obtain ⟨hD,hAY⟩ := hShift (B y)
  let v : A.domain := ⟨R (B y),hD⟩
  have hAy : A v + R (B y) = B y := hAY
  have hEq : A v - (-((1 + (a : ℝ) : ℝ) : ℂ)) • (v : V) = y := by
    change A v - (-((1 + (a : ℝ) : ℝ) : ℂ)) • R (B y) = y
    rw [neg_smul, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
      ← add_assoc, hAy]
    exact hBy
  have h := partialResolvent_left A _ hRes v
  rw [hEq] at h
  exact h

/-- Real continuous functions on the common compact interval can be tested
on a family of distinct Hilbert spaces by the exact original calculus. -/
def shiftedInverseMatrixFunctional (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ InverseSpectrumInterval) (u v : V) :
    C(InverseSpectrumInterval, ℝ) →L[ℝ] ℂ := by
  let e : spectrum ℝ R → InverseSpectrumInterval := fun x => ⟨x.val,hRange x.property⟩
  let e₀ : C(spectrum ℝ R, InverseSpectrumInterval) :=
    ⟨e, continuous_subtype_val.subtype_mk _⟩
  let F : C(InverseSpectrumInterval, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => inner ℂ u (cfcHom hR (f.comp e₀) v)
      map_add' := by
        intro f g
        change inner ℂ u (cfcHom hR (f.comp e₀ + g.comp e₀) v) = _
        rw [map_add, add_apply, inner_add_right]
      map_smul' := by
        intro a f
        change inner ℂ u (cfcHom hR (a • f.comp e₀) v) = _
        rw [map_smul, smul_apply]
        change inner ℂ u ((a : ℂ) • cfcHom hR (f.comp e₀) v) =
          (a : ℂ) • inner ℂ u (cfcHom hR (f.comp e₀) v)
        exact inner_smul_right _ _ _ }
  refine F.mkContinuous (‖u‖ * ‖v‖) fun f => ?_
  have hf : ‖f.comp e₀‖ ≤ ‖f‖ := (ContinuousMap.norm_le (f.comp e₀) (norm_nonneg f)).mpr
    fun x => f.norm_coe_le_norm (e x)
  calc
    ‖inner ℂ u (cfcHom hR (f.comp e₀) v)‖ ≤ ‖u‖ * ‖cfcHom hR (f.comp e₀) v‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖cfcHom hR (f.comp e₀)‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((cfcHom hR (f.comp e₀)).le_opNorm v) (norm_nonneg _)
    _ ≤ (‖u‖ * ‖v‖) * ‖f‖ := by
      rw [norm_cfcHom R (f.comp e₀) hR, mul_assoc, mul_comm ‖v‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
        (norm_nonneg _)

/-- The continuous calculus coefficient has the original uniform test bound. -/
theorem shiftedInverseMatrixFunctional_norm_le (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ InverseSpectrumInterval) (u v : V) :
    ‖shiftedInverseMatrixFunctional R hR hRange u v‖ ≤ ‖u‖ * ‖v‖ := by
  unfold shiftedInverseMatrixFunctional
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Negative resolvent coefficients determine the moving continuous calculus
without a common Hilbert space for the original family. -/
theorem continuous_moving_shiftedInverseMatrixFunctional
    {T : Type*} [TopologicalSpace T] (E : T → Type*)
    [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℂ (E t)] [∀ t, CompleteSpace (E t)]
    (A : ∀ t, E t →ₗ.[ℂ] E t) (R : ∀ t, E t →L[ℂ] E t)
    (hR : ∀ t, IsSelfAdjoint (R t))
    (hRange : ∀ t, spectrum ℝ (R t) ⊆ InverseSpectrumInterval)
    (hShift : ∀ t y, ∃ hy : R t y ∈ (A t).domain, A t ⟨R t y,hy⟩ + R t y = y)
    (hRes : ∀ t (a : ℝ≥0), IsResolventAt (A t) (-((1 + (a : ℝ) : ℝ) : ℂ)))
    (u v : ∀ t, E t) (M : ℝ) (hM : ∀ t, ‖u t‖ * ‖v t‖ ≤ M)
    (hPair : Continuous fun t => inner ℂ (u t) (v t))
    (hNegative : ∀ a : ℝ≥0, Continuous fun t =>
      inner ℂ (u t) (partialResolvent (A t) (-((1 + (a : ℝ) : ℝ) : ℂ)) (v t))) :
    Continuous (fun p : T × C(InverseSpectrumInterval, ℝ) =>
      shiftedInverseMatrixFunctional (R p.1) (hR p.1) (hRange p.1) (u p.1) (v p.1) p.2) := by
  apply continuous_shiftedInverseTest_matrix
    (fun t => shiftedInverseMatrixFunctional (R t) (hR t) (hRange t) (u t) (v t)) M
  · intro t
    exact (shiftedInverseMatrixFunctional_norm_le _ _ _ _ _).trans (hM t)
  · convert hPair using 1
    funext t
    change inner ℂ (u t) (cfcHomSuperset (hR t) (hRange t) 1 (v t)) = _
    rw [map_one]
    rfl
  · intro a
    convert hNegative a using 1
    funext t
    rw [partial_negative_resolvent_eq_real_shifted_cfc (A t) (R t) (hR t) (hRange t)
      (hShift t) a (hRes t a)]
    rfl

end WP.V5.Spectral.SchulzeExact
