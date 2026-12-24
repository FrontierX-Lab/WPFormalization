import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ShiftedInverseSpectrumSupport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectralSupport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The smooth high-inverse cutoff is the literal small eigenspace
projection of the same original differential graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped InnerProductSpace CStarAlgebra

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)
open WP.V5.Spectral.HuangContinuous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The cutoff between the actual quarter threshold and the small mode. -/
def lowInverseCutoff (v x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 4 / 5) / ((v + 1)⁻¹ - 4 / 5))

/-- The small eigenvalue is separated from the reciprocal quarter threshold. -/
theorem inverse_quarter_lt_small (v : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4) :
    (4 / 5 : ℝ) < (v + 1)⁻¹ := by
  rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < v + 1)]
  linarith

/-- The cutoff vanishes on the entire continuous branch. -/
theorem lowInverseCutoff_zero_of_le (v x : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4)
    (hx : x ≤ 4 / 5) : lowInverseCutoff v x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr
      (inverse_quarter_lt_small v hv hvq).le))

/-- The cutoff keeps the actual normalized small mode. -/
theorem lowInverseCutoff_at_small (v : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4) :
    lowInverseCutoff v ((v + 1)⁻¹) = 1 := by
  rw [lowInverseCutoff, div_self (sub_ne_zero.mpr (inverse_quarter_lt_small v hv hvq).ne'),
    Real.smoothTransition.one]

/-- The two-sided shift identifies, on the original Hilbert carrier, the
bounded reciprocal eigenspace and the closed differential eigenspace. -/
theorem shiftedInverse_boundedEigenspace_eq
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ + R y = y)
    (hLeft : ∀ y : A.domain, R (A y + (y : V)) = (y : V))
    (v : ℝ) (hv : 0 ≤ v) :
    boundedRealEigenspace R ((v + 1)⁻¹) = eigenspace A v := by
  have hv₁ : 0 < v + 1 := by positivity
  have hCoeff : ((v : ℂ) + 1) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hv₁.ne'
  have hMul : ((v : ℂ) + 1) * (((v + 1)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, mul_inv_cancel₀ hCoeff]
  ext u
  rw [mem_boundedRealEigenspace, mem_eigenspace_iff]
  constructor
  · intro hu
    obtain ⟨hD,hA⟩ := hRight u
    have hVX : ((v : ℂ) + 1) • R u = u := by
      rw [hu, smul_smul, hMul, one_smul]
    have hU : u ∈ A.domain := hVX ▸ A.domain.smul_mem _ hD
    refine ⟨hU, ?_⟩
    have hA' : A ⟨R u,hD⟩ = u - R u := eq_sub_of_add_eq hA
    have hV : (⟨u,hU⟩ : A.domain) = ((v : ℂ) + 1) • ⟨R u,hD⟩ :=
      Subtype.ext hVX.symm
    rw [hV, A.map_smul, hA', smul_sub, hVX, add_smul, one_smul, add_sub_cancel_right]
  · rintro ⟨hD,hA⟩
    have hL := hLeft ⟨u,hD⟩
    change R (A ⟨u,hD⟩ + u) = u at hL
    rw [hA, show (v : ℂ) • u + u = ((v : ℂ) + 1) • u by rw [add_smul, one_smul],
      map_smul] at hL
    have h := congrArg (fun x : V => (((v + 1)⁻¹ : ℝ) : ℂ) • x) hL
    rw [smul_smul, mul_comm _ ((v : ℂ) + 1), hMul, one_smul] at h
    exact h

/-- The original low-mode projection is exactly the cutoff of the original
shifted inverse. -/
theorem lowInverseCutoff_cfc_eq_actual_projection
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ + R y = y)
    (hLeft : ∀ y : A.domain, R (A y + (y : V)) = (y : V))
    (v : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4)
    (hSpectrum : spectrum ℝ R ⊆ Iic (4 / 5 : ℝ) ∪ {(v + 1)⁻¹})
    (P : V →L[ℂ] V) (hP : IsSelfAdjoint P)
    (hPmem : ∀ x, P x ∈ eigenspace A v) (hPfix : ∀ x ∈ eigenspace A v, P x = x) :
    cfc (p := IsSelfAdjoint) (lowInverseCutoff v) R = P := by
  let X := boundedRealEigenspace R ((v + 1)⁻¹)
  have hX : X = eigenspace A v := shiftedInverse_boundedEigenspace_eq A R hRight hLeft v hv
  have hD : ContDiff ℝ 1 (lowInverseCutoff v) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  rw [cfc_single_spectral_support R hR ((v + 1)⁻¹) (lowInverseCutoff v) hD.continuous
    ((hD.differentiable (by norm_num)) _)
    (fun x hx hxne => lowInverseCutoff_zero_of_le v x hv hvq ((hSpectrum hx).resolve_right hxne)),
    lowInverseCutoff_at_small v hv hvq, Complex.ofReal_one, one_smul]
  ext u : 1
  apply X.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hX]
    exact hPmem u
  · intro w hw
    rw [inner_sub_left]
    have hStar : P.adjoint = P := hP.adjoint_eq
    rw [← ContinuousLinearMap.adjoint_inner_right, hStar, hPfix w (hX ▸ hw), sub_self]

end WP.V5.Spectral.SchulzeExact
