import Papers.WP.Proof.Spectral.EisensteinConstantTerm.VariationalCuspContinuation

/-! At a nonreal spectral value the meromorphic form equation is an
ordinary analytic resolvent equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_form_response_eq_inverse
    (J : D →L[ℂ] H) (hJ : IsCompactOperator J) (eigenvalue : ℂ) (heigenvalue : eigenvalue.im≠0)
    (F : H) (u : D)
    (hu : ∀ v : D, ⟪v,u⟫_ℂ-(eigenvalue+1)*⟪J v,J u⟫_ℂ=⟪J v,F⟫_ℂ) :
    u = Ring.inverse (1-(eigenvalue+1) • formMassSquare J) (J.adjoint F) := by
  let B := 1-(eigenvalue+1) • formMassSquare J
  have hB : IsUnit B := compact_form_shift_isUnit_of_nonreal J hJ eigenvalue heigenvalue
  have h := (compact_form_shift_satisfies_variational_iff J eigenvalue F u).mpr hu
  change B u = J.adjoint F at h
  rw [←h]
  change u=(Ring.inverse B * B) u
  rw [Ring.inverse_mul_cancel _ hB]
  rfl

/-- The genuine completed variational equation forces analyticity on the
open set where the original spectral parameter is nonreal. -/
theorem compact_form_response_analyticAt_of_nonreal
    (J : D →L[ℂ] H) (hJ : IsCompactOperator J) (Λ : ℂ → ℂ) (F : ℂ → H)
    (u : ℂ → D)
    (hu : ∀ s, (Λ s).im≠0 → ∀ v : D,
      ⟪v,u s⟫_ℂ-(Λ s+1)*⟪J v,J (u s)⟫_ℂ=⟪J v,F s⟫_ℂ)
    (s : ℂ) (hΛ : AnalyticAt ℂ Λ s) (hF : AnalyticAt ℂ F s) (hs : (Λ s).im≠0) :
    AnalyticAt ℂ u s := by
  let B (z : ℂ) := 1-(Λ z+1) • formMassSquare J
  have hB : AnalyticAt ℂ B s := analyticAt_const.sub ((hΛ.add analyticAt_const).smul analyticAt_const)
  have hUnit : IsUnit (B s) := compact_form_shift_isUnit_of_nonreal J hJ (Λ s) hs
  have hInv : AnalyticAt ℂ (fun z => Ring.inverse (B z)) s :=
    (analyticOnNhd_inverse (𝕜 := ℂ) (A := D →L[ℂ] D) (B s) hUnit).comp hB
  have hAdj : AnalyticAt ℂ (fun z => J.adjoint (F z)) s := (J.adjoint.analyticAt (F s)).comp hF
  have hVal := (ContinuousLinearMap.id ℂ (D →L[ℂ] D)).analyticAt_bilinear
    (Ring.inverse (B s),J.adjoint (F s)) |>.comp₂ hInv hAdj
  apply hVal.congr
  have hNear : ∀ᶠ z in 𝓝 s, (Λ z).im ∈ ({0} : Set ℝ)ᶜ := by
    apply (Complex.continuous_im.continuousAt.comp hΛ.continuousAt).eventually
    exact isClosed_singleton.isOpen_compl.mem_nhds hs
  filter_upwards [hNear] with z hz
  exact (compact_form_response_eq_inverse J hJ (Λ z) hz (F z) (u z) (hu z hz)).symm

#print axioms compact_form_response_analyticAt_of_nonreal

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
