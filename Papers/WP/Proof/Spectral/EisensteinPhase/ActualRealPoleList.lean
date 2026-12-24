import Papers.WP.Proof.Spectral.EisensteinResidue.ActualResidueGram
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualSourceTarget
import Papers.WP.Proof.Spectral.ResidueRank.Actual
import Papers.WP.Proof.Spectral.EisensteinPhase.FiniteRealDivisor

/-! The genuine determinant divisor on the original residual interval.
Finiteness comes from the compact meromorphic divisor, independently of
the scattering phase decomposition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology
namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ResidualPoleProposal CriticalScattering
open WP.V5.Stage1.ResidueRank WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

/-- Construct the exact real residual divisor of the same physical
scattering determinant. Zeroes and possible scalar cancellation at one
are handled by the actual meromorphic order. -/
theorem actual_scattering_real_divisor_native
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      (∀ x : ℝ, 1 / 2 < x → x ≤ 1 →
        MeromorphicAt (scatteringDeterminant Γ C E) (x : ℂ) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 ↔
          0 < poleMultiplicity s (x : ℂ)) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 →
          meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) =
            ((-(poleMultiplicity s (x : ℂ) : ℤ)) : WithTop ℤ))) := by
  classical
  let φ := scatteringDeterminant Γ C E
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  let U : Set ℂ := Complex.ofReal '' Icc (1 / 2 : ℝ) 1
  have hHalf : AnalyticAt ℂ φ ((1 / 2 : ℝ) : ℂ) := by
    simpa using (actual_scattering_determinant_critical Γ C E hE hf 0).1
  have hMer : MeromorphicOn φ U := by
    rintro z ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with he | hlt
    · rw [← he]
      exact hHalf.meromorphicAt
    · obtain ⟨_w,R,H,_hw,_hRes,_hGram,hH,hL⟩ :=
        EisensteinResidue.actual_eisenstein_residue_gram_native Γ C E hG hE hf x hlt hx.2
      exact (actual_scattering_determinant_pole_order_bound Γ C E hE R H (x : ℂ) hH hL).1
  simpa only [poleMultiplicity] using finite_real_poles_of_meromorphic_interval φ hMer hHalf

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
