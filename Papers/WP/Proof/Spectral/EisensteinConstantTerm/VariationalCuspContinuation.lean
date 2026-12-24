import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactFormMeromorphic
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasForm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticCuspResolventFamily

/-! Entire compact original cusp defects yield meromorphic solutions of the
literal zero-mean form equation in the same finite-area quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

private theorem meromorphicAt_apply_analytic
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {R : ℂ → D →L[ℂ] D} {v : ℂ → D} {s₀ : ℂ}
    (hR : MeromorphicAt R s₀) (hv : AnalyticAt ℂ v s₀) :
    MeromorphicAt (fun s => R s (v s)) s₀ := by
  obtain ⟨n,hn⟩ := hR
  let E := ContinuousLinearMap.id ℂ (D →L[ℂ] D)
  have hEval := E.analyticAt_bilinear ((s₀-s₀)^n • R s₀,v s₀)
  refine ⟨n,?_⟩
  have ha := hEval.comp₂ hn hv
  change AnalyticAt ℂ (fun s => (((s-s₀)^n • R s) (v s))) s₀ at ha
  simpa only [ContinuousLinearMap.smul_apply] using ha

/-- A prescribed entire forcing gives a meromorphic solution of the
same compact shifted Hilbert form, uniquely defined at nonreal energy. -/
theorem exists_meromorphic_compact_form_solution
    {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (hJ : IsCompactOperator J)
    (Λ : ℂ → ℂ) (hΛ : ∀ s, AnalyticAt ℂ Λ s)
    (F : ℂ → H) (hF : ∀ s, AnalyticAt ℂ F s) :
    ∃ W : ℂ → D, Meromorphic W ∧ ∀ s, (Λ s).im ≠ 0 → ∀ v : D,
      ⟪v,W s⟫_ℂ-(Λ s+1)*⟪J v,J (W s)⟫_ℂ = ⟪J v,F s⟫_ℂ := by
  let B := formMassSquare J
  let L (s : ℂ) : D →L[ℂ] D := 1-(Λ s+1) • B
  let W (s : ℂ) := Ring.inverse (L s) (J.adjoint (F s))
  refine ⟨W,?_ ,?_⟩
  · intro s
    have hL : MeromorphicAt (fun s => Ring.inverse (L s)) s := by
      have hParam : AnalyticAt ℂ (fun z => Λ z+1) s := (hΛ s).add analyticAt_const
      have h := compact_selfAdjoint_form_resolvent_meromorphicAt B
        (formMassSquare_compact J hJ) (formMassSquare_selfAdjoint J) (Λ s+1)
      exact h.comp_analyticAt (g := fun z => Λ z+1) (x := s) hParam
    have hR : AnalyticAt ℂ (fun s => J.adjoint (F s)) s :=
      (J.adjoint.analyticAt (F s)).comp (f := F) (hF s)
    exact meromorphicAt_apply_analytic hL hR
  · intro s hs
    have hL : IsUnit (L s) := compact_form_shift_isUnit_of_nonreal J hJ (Λ s) hs
    apply (compact_form_shift_satisfies_variational_iff J (Λ s) (F s) (W s)).mp
    change L s (W s)=J.adjoint (F s)
    change (L s*Ring.inverse (L s)) (J.adjoint (F s))=J.adjoint (F s)
    rw [Ring.mul_inverse_cancel _ hL]
    rfl

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The negative actual compact incoming-cusp forcing has a meromorphic
form-valued continuation with zero means above the fixed physical height. -/
theorem exists_meromorphic_original_cusp_form_response
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (a : ℝ)
    (hDeep : 1/(2*Real.sinh (1/4)) < a) (j : Fin C.count)
    {T : ℝ} (hT : C.height j<T) :
    ∃ (F : ℂ → ActualOperator.H Γ)
      (W : ℂ → originalZeroMeanAtlasForm Γ C hArea a hDeep),
      (∀ s : ℂ, AnalyticAt ℂ F s) ∧
      (∀ s : ℂ, (F s : ActualPDE.Surface Γ → ℂ) =ᵐ[ActualPDE.surfaceArea Γ]
        explicitActualCuspForce Γ C j s T) ∧
      Meromorphic W ∧
      ∀ s : ℂ, 1/2<s.re → s.im≠0 → ∀ v : originalZeroMeanAtlasForm Γ C hArea a hDeep,
        let J := originalZeroMeanAtlasFormMass Γ C hArea a hDeep
        ⟪v,W s⟫_ℂ-(s*(1-s)+1)*⟪J v,J (W s)⟫_ℂ = ⟪J v,-F s⟫_ℂ := by
  obtain ⟨F,hF,hForce⟩ := exists_entire_actual_cusp_force Γ C j hArea hT
  let J := originalZeroMeanAtlasFormMass Γ C hArea a hDeep
  let Λ (s : ℂ) := s*(1-s)
  have hΛ (s : ℂ) : AnalyticAt ℂ Λ s := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  obtain ⟨W,hW,hEq⟩ := exists_meromorphic_compact_form_solution J
    (original_zero_mean_atlas_form_mass_compact Γ C hG hArea a hDeep)
    Λ hΛ (fun s => -F s) (fun s => (hF s).neg)
  refine ⟨F,W,hF,hForce,hW,fun s hs hI => ?_⟩
  have hE : (Λ s).im=(1-2*s.re)*s.im := by
    simp only [Λ,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  have hNE : (Λ s).im≠0 := by rw [hE]; exact mul_ne_zero (by linarith) hI
  exact hEq s hNE

#print axioms exists_meromorphic_compact_form_solution
#print axioms exists_meromorphic_original_cusp_form_response

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
