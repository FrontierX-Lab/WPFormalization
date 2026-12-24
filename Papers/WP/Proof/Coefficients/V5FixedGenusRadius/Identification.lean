import Papers.WP.Proof.Coefficients.V5FixedGenusTails.CommonConstant
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.MarkedRadius
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.BoundaryGraph
open scoped Topology

/-- Whole coefficient identity, including EVERY unstable initial term.
No stability of the unextended (g,p) and no p>0 premise is imposed. -/
theorem coefficient_eq_real_taylor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p j : ℕ) : fixedGenusMarkedCoefficient P G g p j =
      realCoeff (iteratedDeriv p (Phi P g)) j := by
  by_cases hs : Stable g (j+p)
  · rw [fixedGenusMarkedCoefficient,ite_eq_left hs,
      Geometry.cuspVolume_eq_volumeModel P G g (j+p) hs,WP.FixedGenus.derivative_coefficient_volume]
  · rw [fixedGenusMarkedCoefficient,ite_eq_right hs]
    exact (cusp_coefficient_unstable P g p j (by simpa only [Nat.add_comm] using hs)).symm

theorem complex_coefficient_real (P : PsiTheory) (g p j : ℕ) :
    (WP.coeff (iteratedDeriv p (Phi P g)) j).im=0 := by
  rw [WP.coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,PositiveConvolution.Phi_iteratedDeriv_zero]
  have he : ((shifted P g (List.replicate (j+p) 0) 0 : ℝ) : ℂ)/(j.factorial : ℂ) =
      ((shifted P g (List.replicate (j+p) 0) 0/(j.factorial : ℝ) : ℝ) : ℂ) := by norm_cast
  rw [he,Complex.ofReal_im]

theorem actual_series_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (z : ℂ) (hz : ‖z‖<xCritical) :
    HasSum (fun j : ℕ => (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)
      (iteratedDeriv p (Phi P g) z) := by
  have he : (fun j : ℕ => WP.coeff (iteratedDeriv p (Phi P g)) j*z^j) =
      (fun j : ℕ => (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j) := by
    funext j
    rw [coefficient_eq_real_taylor]
    have hc : (realCoeff (iteratedDeriv p (Phi P g)) j : ℂ)=WP.coeff (iteratedDeriv p (Phi P g)) j := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using (complex_coefficient_real P g p j).symm
    rw [hc]
  rw [← he]
  exact marked_generating_hasSum P g p z hz

theorem actual_series_analytic (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' j : ℕ, (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)
      (Metric.ball 0 xCritical) := by
  intro z hz
  have he : (fun z : ℂ => ∑' j : ℕ, (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j) =ᶠ[𝓝 z]
      iteratedDeriv p (Phi P g) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (actual_series_hasSum P G g p w (by simpa only [Metric.mem_ball,dist_zero_right] using hw)).tsum_eq
  exact (marked_generating_analytic_disk P g p z hz).congr he.symm

end WP.V5.Stage1.MarkedRadius
