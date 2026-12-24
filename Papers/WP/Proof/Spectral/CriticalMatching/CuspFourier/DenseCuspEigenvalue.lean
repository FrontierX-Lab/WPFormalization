import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspZeroForm
import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaL2Limit
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual

/-! The deterministic cusp-form Rayleigh comparison of Corollary 18.4. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every representative of the actual cuspidal subspace has zero
period means on the original fixed-circumference tails. -/
theorem cuspidal_hasZeroTailMeans (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hcusp : hf.toLp f ∈ Cusps.cuspidalSubspace C) :
    HasZeroTailMeans C b f := by
  have hb : 0 < b := inv_pos.mp ((by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))).trans hdeep)
  exact hasZeroTailMeans_of_zeroConstantTerms C hb
    ((Cusps.actual_cuspidalSubspace_mem_iff_zeroConstantTerms C hf).mp hcusp)

/-- On the same actual surface every nonzero cuspidal eigenfunction has
eigenvalue at least the cusp-zero variational bottom. All multiplicities
are included because this applies to every vector in the eigenspace. -/
theorem eta_le_cuspidal_eigenvalue (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (lam : ℝ) (hlam : 0 ≤ lam) (u : ActualPDE.L2Space Γ) (hu : u ≠ 0)
    (heigen : u ∈ Cusps.cuspidalEigenspace C hG lam) : eta C b ≤ ENNReal.ofReal lam := by
  let A := ActualOperator.laplacian Γ hG
  obtain ⟨v, hv, hVu⟩ := Submodule.mem_map.mp heigen.1
  have hv' : A v = (lam : ℂ) • (v : ActualPDE.L2Space Γ) := by
    apply sub_eq_zero.mp
    exact LinearMap.mem_ker.mp hv
  change (v : ActualPDE.L2Space Γ) = u at hVu
  let f : ActualPDE.Surface Γ → ℂ := u
  have hf : MemLp f 2 (ActualPDE.surfaceArea Γ) := Lp.memLp u
  have hr : hf.toLp f = u := Lp.toLp_coeFn u hf
  have hform : weakEnergy Γ f = ENNReal.ofReal (lam * ‖u‖ ^ 2) := by
    rw [← FermiCollar.ApprovedClassical.actual_form_dictionary Γ hG f hf, hr, ← hVu,
      WP.V5.Spectral.OriginalRayleigh.source_energy_eq_domain_inner Γ hG, hv',
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hmass : squareMass f univ = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [squareMass, Measure.restrict_univ, l2_square_mass_eq _ hf, hr]
  have hnorm : ENNReal.ofReal (‖u‖ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))).ne'
  have hb := cuspidal_hasZeroTailMeans C b hdeep hf (hr ▸ heigen.2)
  have hfinite := hform.symm ▸ (ENNReal.ofReal_lt_top : ENNReal.ofReal (lam * ‖u‖ ^ 2) < ⊤)
  calc
    eta C b ≤ weakEnergy Γ f / squareMass f univ := by
      unfold eta
      exact iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le (hr ▸ hu)
        (iInf_le_of_le hfinite (iInf_le_of_le hb le_rfl))))
    _ = ENNReal.ofReal lam := by
      rw [hform, hmass, ENNReal.ofReal_mul hlam,
        ENNReal.mul_div_cancel_right hnorm ENNReal.ofReal_ne_top]

end WP.V5.Stage1.DenseCuspZero
