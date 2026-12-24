import Papers.WP.Proof.Coefficients.V5FixedGenusTails.CommonConstant
import Papers.WP.Proof.Volumes.FixedGenusNormalization

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open Filter WP.External WP.Task2.CoefficientsWindows
open scoped Topology

/-- The common-constant tail belongs to the literal original Phi derivatives.
Only the finite unstable prefix is omitted in the geometric coefficient. -/
theorem numerical_all_markings_common_constant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ,
      Tendsto (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j /
          Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1))
        atTop (𝓝 (B/xCritical^p)) := by
  obtain ⟨B,hB,hlimit⟩ := fixed_genus_all_markings_common_constant P G g
  refine ⟨B,hB,?_⟩
  intro p
  apply (hlimit p).congr'
  filter_upwards [eventually_ge_atTop 3] with j hj
  have hs : Stable g (j+p) := by unfold Stable;omega
  rw [fixedGenusMarkedCoefficient,ite_eq_left hs,
    Geometry.cuspVolume_eq_volumeModel P G g (j+p) hs,
    WP.FixedGenus.derivative_coefficient_volume]

end WP.V5.Stage1.FixedGenusTails
