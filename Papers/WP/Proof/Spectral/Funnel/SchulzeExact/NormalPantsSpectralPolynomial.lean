import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointExactSpectralFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveFunnelCompletion
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SmallSpectralPoleFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeFactors.Dimension
import Papers.WP.Proof.Spectral.Classical.PantsSmallSpectrum
import Papers.WP.Proof.Spectral.Classical.PantsBottomEigenvalue
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.ActualEnergyContinuity
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow

/-! The exact original nonnegative-waist polynomial, once the literal
positive quotients have their complete three-ended topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.SchulzeFactors
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.FunnelSmoothFamily

namespace WP.V5.Spectral.SchulzeExact

private theorem normalPositiveFunnelFamily (F : NormalSourceFamily) : ActualFunnelFamily where
  discrete s := F.discrete ⟨s.val,s.property.le⟩
  free s := F.free ⟨s.val,s.property.le⟩
  graph s := F.graph ⟨s.val,s.property.le⟩

private theorem normal_positive_small_spectral_data (F : NormalSourceFamily)
    (s : ℝ≥0) (hs : 0 < (s : ℝ))
    (hp : Nonempty (OrbitSurface (sourceParabolicAtWaist (s : ℝ) hs) ≃ₜ PantsInterior)) :
    let _ := F.discrete s
    let _ := F.free s
    let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    (∀ t : ℝ, t < 1 / 4 → (IsEigenvalue A t ↔ t = modelEnergy s.val)) ∧
      Module.finrank ℂ (eigenspace A (modelEnergy s.val)) = 1 := by
  dsimp only
  let : DiscreteTopology (sourceGroup s) := F.discrete s
  let : IsCancelSMul (sourceGroup s) ℍ := F.free s
  let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
  let u : Waist := ⟨s.val,hs⟩
  let R := sourceParabolicAtWaist (s : ℝ) hs
  let l := literalWaistLift u
  let Fplus := normalPositiveFunnelFamily F
  have hB : sInf (realSpectrum A) = modelEnergy s.val :=
    actual_funnel_spectral_bottom Fplus u
  have hThreshold : modelEnergy s.val < 1 / 4 := modelEnergy_below_quarter _
  have hEig : IsEigenvalue A (modelEnergy s.val) := by
    have hNative := WP.V5.Spectral.Classical.pants_bottom_eigenvalue R l
      (F.discrete s) (F.free s) (F.graph s) hp
      (by change sInf (realSpectrum A) < _; rw [hB]; exact hThreshold)
    change IsEigenvalue A (sInf (realSpectrum A)) at hNative
    rwa [hB] at hNative
  have hDim : extendedDimension (⨆ t : {r : ℝ // r ≤ 1 / 4}, eigenspace A t.val) ≤ 1 :=
    WP.V5.Spectral.Classical.pants_small_spectrum_bound R l
      (F.discrete s) (F.free s) (F.graph s) hp
  refine ⟨?_,?_⟩
  · intro t ht
    refine ⟨subquarter_eigenvalue_unique A _ hThreshold.le hEig hDim t ht.le,?_⟩
    rintro rfl
    exact hEig
  · exact finrank_eq_one_of_extended_dimension _ hEig
      ((extendedDimension_mono (eigenspace_le_subquarter_span A _ hThreshold.le)).trans hDim)

/-- Below one quarter the literal original operator has exactly its
actual Hecke bottom, with full complex eigenspace dimension one. -/
theorem actual_normal_small_spectral_data (F : NormalSourceFamily) (s : ℝ≥0) :
    let _ := F.discrete s
    let _ := F.free s
    let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    (∀ t : ℝ, t < 1 / 4 → (IsEigenvalue A t ↔ t = modelEnergy s.val)) ∧
      Module.finrank ℂ (eigenspace A (modelEnergy s.val)) = 1 := by
  by_cases hs : s = 0
  · subst s
    dsimp only
    have hZero : modelEnergy (0 : ℝ≥0).val = 0 := modelEnergy_at_zero
    rw [hZero]
    exact ⟨zero_waist_actual_small_eigenvalue_iff F,zero_waist_actual_constant_mode_finrank F⟩
  · have hpos : 0 < (s : ℝ) :=
      lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
    exact normal_positive_small_spectral_data F s hpos (literal_positive_pants_topology ⟨s.val,hpos⟩)

/-- Actual full multiplicity and spectral finiteness for every waist,
including its original zero mode. The complete topology required at
positive parameters belongs to the very same normalized quotient. -/
theorem actual_normal_full_small_spectral_data (F : NormalSourceFamily) :
    fullSmallSpectrumFinite F ∧ ∀ s : ℝ≥0, ∀ z : ℂ,
      fullSmallSpectralPolynomial F s z = (modelEnergy s.val : ℂ) - z * (1 - z) := by
  let hData := actual_normal_small_spectral_data F
  classical
  have hKey (s : ℝ≥0) (t : ℝ) :
      let _ := F.discrete s
      let _ := F.free s
      let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
      (IsEigenvalue A t ∧ t < 1 / 4) ↔ t = modelEnergy s.val := by
    constructor
    · exact fun h => ((hData s).1 t h.2).mp h.1
    · intro ht
      have ht' : t < 1 / 4 := by
        rw [ht]
        exact modelEnergy_below_quarter _
      exact ⟨((hData s).1 t ht').mpr ht,ht'⟩
  constructor
  · intro s
    let : DiscreteTopology (sourceGroup s) := F.discrete s
    let : IsCancelSMul (sourceGroup s) ℍ := F.free s
    let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    refine ⟨?_,?_⟩
    · have hSet : {t : ℝ | IsEigenvalue A t ∧ t < 1 / 4} = {modelEnergy s.val} :=
        Set.ext (hKey s)
      change Set.Finite {t : ℝ | IsEigenvalue A t ∧ t < 1 / 4}
      rw [hSet]
      exact Set.finite_singleton _
    · intro t ht hBelow
      have hEq := (hKey s t).mp ⟨ht,hBelow⟩
      rw [hEq]
      exact Module.finite_of_finrank_eq_succ (hData s).2
  · intro s z
    let : DiscreteTopology (sourceGroup s) := F.discrete s
    let : IsCancelSMul (sourceGroup s) ℍ := F.free s
    let A := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    change (∏ᶠ t : ℝ, if IsEigenvalue A t ∧ t < 1 / 4 then
      ((t : ℂ) - z * (1 - z)) ^ Module.finrank ℂ (eigenspace A t) else 1) = _
    have hKey' (t : ℝ) : (IsEigenvalue A t ∧ t < 1 / 4) ↔ t = modelEnergy s.val :=
      hKey s t
    simp_rw [hKey']
    rw [finprod_eq_single _ (modelEnergy s.val) (fun t ht => ite_eq_right ht)]
    have hD : Module.finrank ℂ (eigenspace A (modelEnergy s.val)) = 1 := (hData s).2
    simp only [eq_self,ite_true,hD,pow_one]

/-- The same full spectral polynomial with the constant endpoint mode
retained is jointly continuous on the original closed waist family. -/
theorem actual_normal_full_small_spectral_polynomial_continuous (F : NormalSourceFamily) :
    Continuous (fun p : ℝ≥0 × ℂ => fullSmallSpectralPolynomial F p.1 p.2) := by
  simp_rw [(actual_normal_full_small_spectral_data F).2]
  exact (Complex.continuous_ofReal.comp
    (literal_modelEnergy_continuous.comp (continuous_subtype_val.comp continuous_fst))).sub
      (continuous_snd.mul (continuous_const.sub continuous_snd))

/-- On the original Euler domain the genuine full small spectrum factor
is nonzero, with no omission of the zero eigenvalue at pinching. -/
theorem actual_normal_full_small_spectral_polynomial_euler_ne_zero (F : NormalSourceFamily)
    (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    fullSmallSpectralPolynomial F s z ≠ 0 := by
  rw [(actual_normal_full_small_spectral_data F).2]
  intro h
  have hEq := sub_eq_zero.mp h
  have hIm := congrArg Complex.im hEq.symm
  rw [Complex.ofReal_im] at hIm
  have hZ := (right_spectral_parameter_real_iff z (by linarith)).mp hIm
  have hRe := congrArg Complex.re hEq
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,hZ,mul_zero,sub_zero] at hRe
  have hS : 0 ≤ modelEnergy s.val := by
    rcases s.property.lt_or_eq with hp | hs
    · exact (modelEnergy_positive s.val hp).le
    · rw [← hs,modelEnergy_at_zero]
  have hNeg : z.re * (1 - z.re) < 0 :=
    mul_neg_of_pos_of_neg (zero_lt_one.trans hz) (sub_neg.mpr hz)
  linarith

/-- The full polynomial has its actual entire complex dependence. -/
theorem actual_normal_full_small_spectral_polynomial_analytic (F : NormalSourceFamily)
    (s : ℝ≥0) (z : ℂ) : AnalyticAt ℂ (fullSmallSpectralPolynomial F s) z := by
  have hF : fullSmallSpectralPolynomial F s =
      fun w : ℂ => (modelEnergy s.val : ℂ) - w * (1 - w) :=
    funext ((actual_normal_full_small_spectral_data F).2 s)
  rw [hF]
  exact analyticAt_const.sub (analyticAt_id.mul (analyticAt_const.sub analyticAt_id))

end WP.V5.Spectral.SchulzeExact
