import Papers.WP.Proof.Analysis.PlanarRegularity.LocalEllipticRegularity
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.RegularityDefinitions

/-! Local smoothness on the original upper half-plane coordinates.
Apply the planar Laplacian theorem to the original local lift with smooth
potential `-ell / (Im z)^2`. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.C2EigenfunctionProposal
open Set WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ContDiff

theorem actual_c2_eigenfunction_local_smoothness : ActualC2EigenfunctionSmoothTarget := by
  intro Γ _ _ ell f hf he
  let u := ActualPDE.zeroExtendedLift Γ f
  let U := ActualPDE.upperHalfPlaneSet
  let V (z : ℂ) := -(ell : ℂ) / ((z.im : ℂ) ^ 2)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hV : ContDiffOn ℝ ∞ V U := by
    have hDen : ContDiffOn ℝ ∞ (fun z : ℂ => z.im ^ 2) U :=
      (Complex.imCLM.contDiff.pow 2).contDiffOn
    have hNum : ContDiffOn ℝ ∞ (fun _ : ℂ => -ell) U := contDiffOn_const
    have hNonzero (z : ℂ) (hz : z ∈ U) : z.im ^ 2 ≠ 0 :=
      pow_ne_zero 2 (show 0 < z.im from hz).ne'
    have hReal := hNum.div hDen hNonzero
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hReal).congr ?_
    intro z hz
    change (-(ell : ℂ) / ((z.im : ℂ) ^ 2)) = (((-ell) / (z.im ^ 2) : ℝ) : ℂ)
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
  refine WP.Analysis.PlanarRegularity.smooth_of_laplacian_eq_mul hU hf hV ?_
  intro z hz
  have hp : 0 < z.im := hz
  have hez := he ⟨z, hp⟩
  have heq : -((z.im : ℂ) ^ 2) * Laplacian.laplacian u z = (ell : ℂ) * u z := by
    simpa only [u, ActualPDE.positiveHyperbolicExpression, ActualPDE.zeroExtendedLift,
      UpperHalfPlane.mk_im, UpperHalfPlane.coe_mk, dite_eq_left hp, Complex.ofReal_pow] using hez
  change Laplacian.laplacian u z = (-(ell : ℂ) / ((z.im : ℂ) ^ 2)) * u z
  have hn : (z.im : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hn]
  linear_combination -heq

end WP.V5.Stage1.C2EigenfunctionProposal
