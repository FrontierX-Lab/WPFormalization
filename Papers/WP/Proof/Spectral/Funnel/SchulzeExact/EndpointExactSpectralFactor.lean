import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointAreaBound
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointSpectrum
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.MeasureAndDimension
import Papers.WP.Proof.External.ActualResidualScattering

/-! The true area budget of the zero-waist quotient and the original
full small point count leave only its simple constant pole. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum

/-- The actual two-strip area cap and geometric Gauss–Bonnet determine
the endpoint's Euler characteristic and its original total area. -/
theorem zero_waist_source_negativeEuler :
    let := literalNormalSourceFamily.discrete 0
    let := literalNormalSourceFamily.free 0
    CompleteFiniteType.negativeEuler (sourceGroup 0) zero_waist_source_area_ne_top = 1 := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0
  let Γ := sourceGroup 0
  let e := CompleteFiniteType.negativeEuler Γ zero_waist_source_area_ne_top
  have hE : 0 < e := CompleteFiniteType.negativeEuler_pos Γ zero_waist_source_area_ne_top
  have hp : 0 ≤ 2 * Real.pi * (e : ℝ) := by positivity
  have hb : 0 ≤ 2 * Real.pi := by positivity
  have hArea : OrbitSurface.area Γ univ ≤ ENNReal.ofReal (2 * Real.pi) :=
    zero_waist_source_area_le_two_pi
  rw [CompleteFiniteType.geometric_gauss_bonnet Γ zero_waist_source_area_ne_top] at hArea
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rw [ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal hb] at h
  have hReal : (e : ℝ) ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using h)
    (by positivity : 0 < 2 * Real.pi)
  have hNat : e ≤ 1 := by exact_mod_cast hReal
  exact le_antisymm hNat hE

/-- The endpoint actual eigenvalue set below one quarter consists of
zero alone. The nonzero candidates are tested against the genuine full
spectral count and the finite positive window. -/
theorem zero_waist_actual_small_eigenvalue_iff (F : NormalSourceFamily) (t : ℝ) (ht : t < 1 / 4) :
    let := F.discrete 0
    let := F.free 0
    IsEigenvalue (ActualOperator.laplacian (sourceGroup 0) (F.graph 0)) t ↔ t = 0 := by
  let : DiscreteTopology (sourceGroup 0) := F.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := F.free 0
  let Γ := sourceGroup 0
  let hG := F.graph 0
  let A := ActualOperator.laplacian Γ hG
  let hf : OrbitSurface.area Γ univ ≠ ⊤ := zero_waist_source_area_ne_top
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hf.lt_top⟩
  have hEuler : CompleteFiniteType.negativeEuler Γ hf = 1 := zero_waist_source_negativeEuler
  have hCount := WP.V5.Stage1.RegularizedHeat.Classical.actual_full_small_point_count Γ hG hf
  have hCount' := (actual_full_small_point_bound_iff_window_finrank_bound Γ hG hf).mp hCount
  let W := actualWindowSpace Γ hG (1 / 4)
  let : FiniteDimensional ℂ W := actualWindowSpace_finite Γ hG (1 / 4)
  have hRank : Module.finrank ℂ W = 0 := by
    rw [hEuler] at hCount'
    change 1 + Module.finrank ℂ W ≤ 1 at hCount'
    omega
  have hZero : W = ⊥ := Submodule.finrank_eq_zero.mp hRank
  constructor
  · intro hEig
    rcases lt_trichotomy t 0 with hn | he | hp
    · exact (hEig (WP.V5.Stage1.RegularizedHeat.SignedIntegrals.negative_eigenspace_eq_bot A
        (ActualOperator.actual_laplacian_nonnegative Γ hG) t hn)).elim
    · exact he
    · let e : ActualOperator.LowEnergy := ⟨t,hp.le,ht⟩
      have hLe : eigenspace A t ≤ W := eigenspace_le_actualWindowSpace Γ hG (1 / 4) e hp ht.le
      exact (hEig (le_bot_iff.mp (hZero ▸ hLe))).elim
  · rintro rfl hZeroEigen
    have hSimple := zero_waist_actual_constant_mode_finrank F
    change Module.finrank ℂ (eigenspace A 0) = 1 at hSimple
    change eigenspace A 0 = ⊥ at hZeroEigen
    have hRank₀ : Module.finrank ℂ (eigenspace A 0) = 0 :=
      (congrArg (fun s : Submodule ℂ (ActualPDE.L2Space Γ) => Module.finrank ℂ s)
        hZeroEigen).trans (finrank_bot ℂ (ActualPDE.L2Space Γ))
    exact Nat.zero_ne_one (hRank₀.symm.trans hSimple)

/-- The exact full small polynomial at pinching is the factor of the
constant eigenvalue, with its actual complex multiplicity. -/
theorem zero_waist_actual_fullSmallSpectralPolynomial (F : NormalSourceFamily) (z : ℂ) :
    fullSmallSpectralPolynomial F 0 z = -z * (1 - z) := by
  classical
  let : DiscreteTopology (sourceGroup 0) := F.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := F.free 0
  let A := ActualOperator.laplacian (sourceGroup 0) (F.graph 0)
  have hSet (t : ℝ) : (IsEigenvalue A t ∧ t < 1 / 4) ↔ t = 0 := by
    constructor
    · exact fun h => (zero_waist_actual_small_eigenvalue_iff F t h.2).mp h.1
    · intro ht
      have h : t < 1 / 4 := ht ▸ (by norm_num : (0 : ℝ) < 1 / 4)
      exact ⟨(zero_waist_actual_small_eigenvalue_iff F t h).mpr ht,h⟩
  have hDim := zero_waist_actual_constant_mode_finrank F
  change Module.finrank ℂ (eigenspace A 0) = 1 at hDim
  change (∏ᶠ t : ℝ, if IsEigenvalue A t ∧ t < 1 / 4 then
    ((t : ℂ) - z * (1 - z)) ^ Module.finrank ℂ (eigenspace A t) else 1) = _
  simp_rw [hSet]
  rw [finprod_eq_single _ 0 (fun t ht => ite_eq_right ht)]
  simp [hDim,neg_mul]

end WP.V5.Spectral.SchulzeExact
