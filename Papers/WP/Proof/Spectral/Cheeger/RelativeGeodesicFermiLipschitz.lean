import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeamLength

/-! A Lipschitz bound on bounded radial bands of the physical Fermi map. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation
open scoped MatrixGroups UpperHalfPlane

/-- The normal unit bound and the longitudinal cosh bound give a joint
metric estimate on the original quotient, uniform across the whole band. -/
theorem actual_fermi_lipschitzOn_radial_band
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (1 + ell * Real.cosh R))
      (actualFermiMap Γ A ell) {p | |p.1| ≤ R} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p _ q hq
  have hnormal := (actual_fermi_normal_lipschitz Γ A ell p.2).dist_le_mul p.1 q.1
  have hparallel := (lipschitz_actual_fermi_parallel Γ A ell q.1 hell).dist_le_mul p.2 q.2
  rw [NNReal.coe_one, one_mul] at hnormal
  rw [Real.coe_toNNReal _ (mul_nonneg hell (Real.cosh_pos q.1).le)] at hparallel
  change |q.1| ≤ R at hq
  have hcosh : Real.cosh q.1 ≤ Real.cosh R :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hR] using hq)
  have hscale : 0 ≤ ell * Real.cosh R := mul_nonneg hell (Real.cosh_pos R).le
  rw [Real.coe_toNNReal _ (add_nonneg zero_le_one hscale)]
  calc
    _ ≤ dist (actualFermiMap Γ A ell p) (actualFermiMap Γ A ell (q.1, p.2)) +
        dist (actualFermiMap Γ A ell (q.1, p.2)) (actualFermiMap Γ A ell q) :=
      dist_triangle _ _ _
    _ ≤ dist p.1 q.1 + (ell * Real.cosh q.1) * dist p.2 q.2 :=
      add_le_add hnormal hparallel
    _ ≤ dist p q + (ell * Real.cosh R) * dist p q := by
      apply add_le_add
      · rw [Prod.dist_eq]
        exact le_max_left _ _
      · apply mul_le_mul (mul_le_mul_of_nonneg_left hcosh hell) _ dist_nonneg hscale
        rw [Prod.dist_eq]
        exact le_max_right _ _
    _ = (1 + ell * Real.cosh R) * dist p q := by ring

end WP.Spectral.RelativeGeodesic
