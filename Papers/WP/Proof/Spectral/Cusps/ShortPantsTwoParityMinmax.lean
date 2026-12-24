import Papers.WP.Proof.Spectral.Cusps.ShortPantsEvenOddL2
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedActualCompleteFormMinmax
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! The original two parity trials use two strictly positive point-spectral
slots of the same actual closed operator, by the registered form minmax. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal Matrix

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.FermiCollar.ApprovedClassical
open WP.V5.DenseSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- The actual even/odd trial plane of the closed form gives two positive
point eigenvalues counted with multiplicity in the same subquarter window. -/
theorem actual_even_odd_trials_force_two_positive_modes
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (σ : OrbitSurface Γ ≃ᵢ OrbitSurface Γ)
    (hMP : MeasurePreserving σ (OrbitSurface.area Γ) (OrbitSurface.area Γ))
    (hPres : ∀ f : OrbitSurface Γ → ℂ, weakEnergy Γ (f ∘ σ) = weakEnergy Γ f)
    (u v : OrbitSurface Γ → ℂ)
    (hu : MemLp u 2 (OrbitSurface.area Γ)) (hv : MemLp v 2 (OrbitSurface.area Γ))
    (hu0 : hu.toLp u ≠ 0) (hv0 : hv.toLp v ≠ 0)
    (hPerpU : hu.toLp u ∈ (ActualOperator.laplacian Γ hG).kerᗮ)
    (hPerpV : hv.toLp v ∈ (ActualOperator.laplacian Γ hG).kerᗮ)
    {a b c d : Plane → ℂ} (hU : IsWeakGradient Γ u a b) (hV : IsWeakGradient Γ v c d)
    (hEven : ∀ x, u (σ x) = u x) (hOdd : ∀ x, v (σ x) = -v x)
    (t : ℝ) (ht : 0 < t) (ht₀ : t < 1/4)
    (hTrialU : weakEnergy Γ u ≤ ENNReal.ofReal (t * ‖hu.toLp u‖ ^ 2))
    (hTrialV : weakEnergy Γ v ≤ ENNReal.ofReal (t * ‖hv.toLp v‖ ^ 2)) :
    2 ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ioc 0 t) := by
  let X := hu.toLp u
  let Y := hv.toLp v
  let V := Submodule.span ℂ ({X,Y} : Set (ActualPDE.L2Space Γ))
  have hInner : inner ℂ X Y = 0 := actual_even_odd_inner_zero Γ σ hMP u v hu hv hEven hOdd
  have hPyth (s r : ℂ) :
      ‖s • X + r • Y‖ ^ 2 = ‖s‖ ^ 2 * ‖X‖ ^ 2 + ‖r‖ ^ 2 * ‖Y‖ ^ 2 := by
    have h : inner ℂ (s • X) (r • Y) = 0 := by
      simp [inner_smul_left,inner_smul_right,hInner]
    have hp : ‖s • X + r • Y‖ ^ 2 = ‖s • X‖ ^ 2 + ‖r • Y‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rw [hp,norm_smul,norm_smul,mul_pow,mul_pow]
  have hLi : LinearIndependent ℂ ![X,Y] := by
    apply LinearIndependent.pair_iff.mpr
    intro s r h
    have hn : ‖s‖ ^ 2 * ‖X‖ ^ 2 + ‖r‖ ^ 2 * ‖Y‖ ^ 2 = 0 := by simpa [h] using (hPyth s r).symm
    have hm (x y : ℝ) (hx : 0 < y) : x^2 * y^2 = 0 → x = 0 := by
      intro h0
      by_contra hn
      exact (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 hx.ne')) h0
    have h₁ := hm ‖s‖ ‖X‖ (norm_pos_iff.mpr hu0)
      (by nlinarith only [hn,mul_nonneg (sq_nonneg ‖r‖) (sq_nonneg ‖Y‖),
        mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖X‖)])
    have h₂ := hm ‖r‖ ‖Y‖ (norm_pos_iff.mpr hv0)
      (by nlinarith only [hn,mul_nonneg (sq_nonneg ‖r‖) (sq_nonneg ‖Y‖),
        mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖X‖)])
    exact ⟨norm_eq_zero.mp h₁,norm_eq_zero.mp h₂⟩
  have hRange : range (![X,Y] : Fin 2 → ActualPDE.L2Space Γ) = {X,Y} := by
    ext q
    simp [or_comm]
  have hDim : Module.finrank ℂ V = 2 := by
    unfold V
    rw [← hRange,finrank_span_eq_card hLi,Fintype.card_fin]
  let hVfin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ
    ((finite_singleton Y).insert X)
  have hK : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ := by
    apply Submodule.span_le.mpr
    intro p hp
    rcases hp with hp | hp
    · exact (mem_singleton_iff.mp hp) ▸ hPerpU
    · exact (mem_singleton_iff.mp hp).symm ▸ hPerpV
  have hEnergy : ∀ p ∈ V, ActualDualEnergy.energy Γ hG p ≤ ENNReal.ofReal (t * ‖p‖ ^ 2) := by
    intro p hp
    obtain ⟨s,r,rfl⟩ := Submodule.mem_span_pair.mp hp
    let f := s • u + r • v
    let hf : MemLp f 2 (OrbitSurface.area Γ) := (hu.const_smul s).add (hv.const_smul r)
    have hRep : hf.toLp f = s • X + r • Y := rfl
    have hEven' : (s • u) ∘ σ = s • u := funext fun x =>
      congrArg (fun y : ℂ => s • y) (hEven x)
    have hOdd' : (r • v) ∘ σ = -(r • v) := by
      funext x
      change r • v (σ x) = -(r • v x)
      rw [hOdd x,smul_neg]
    have hSum : weakEnergy Γ f =
        ENNReal.ofReal (‖s‖ ^ 2) * weakEnergy Γ u + ENNReal.ofReal (‖r‖ ^ 2) * weakEnergy Γ v := by
      change weakEnergy Γ (s • u + r • v) = _
      rw [actual_weakEnergy_even_add_odd_eq Γ σ hPres
        (actual_smul_isWeakGradient Γ hU s) (actual_smul_isWeakGradient Γ hV r)
        hEven' hOdd',
        actual_weakEnergy_smul Γ hU s,actual_weakEnergy_smul Γ hV r]
    calc
      _ = weakEnergy Γ f := by
        rw [← hRep,actual_form_dictionary Γ hG f hf]
      _ ≤ ENNReal.ofReal (‖s‖ ^ 2) * ENNReal.ofReal (t * ‖X‖ ^ 2) +
          ENNReal.ofReal (‖r‖ ^ 2) * ENNReal.ofReal (t * ‖Y‖ ^ 2) := by
        rw [hSum]
        exact add_le_add (mul_le_mul' le_rfl hTrialU) (mul_le_mul' le_rfl hTrialV)
      _ = _ := by
        rw [hPyth, ← ENNReal.ofReal_mul (sq_nonneg ‖s‖), ← ENNReal.ofReal_mul (sq_nonneg ‖r‖),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hEss : essentialRealSpectrum (ActualOperator.laplacian Γ hG) ∩ Iio (1/4 : ℝ) = ∅ := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Γ hG hNC).2.1,Ici_inter_Iio,Ico_self]
  have h := actual_complete_form_minmax Γ hG (ActualOperator.laplacian_selfAdjoint Γ hG)
    (ActualOperator.laplacian_nonnegative Γ hG) (1/4) (by norm_num) hEss V hVfin hK t ht ht₀ hEnergy
  simpa only [hDim,Nat.cast_ofNat] using h

end WP.V5.Spectral.ShortPantsResidual
