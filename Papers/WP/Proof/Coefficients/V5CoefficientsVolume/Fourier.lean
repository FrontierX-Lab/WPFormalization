import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Volumes.BoundaryFourierDomination

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution

theorem geometric_boundary_fourier_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i,0≤L i) (x : ℝ) (hx : x∈Ioo 0 xCritical) (θ : ℝ) :
    ‖geometricBoundaryGenerating P G g p L ((x : ℂ)*Complex.exp (Complex.I*θ))‖/
      (geometricBoundaryGenerating P G g p L x).re≤
        ‖universalV P ((x : ℂ)*Complex.exp (Complex.I*θ))/universalV P x‖^(complexity g p) := by
  have hz : ‖(x : ℂ)*Complex.exp (Complex.I*θ)‖=x := by
    have hc : ‖(x : ℂ)‖=x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1.le]
    rw [norm_mul,hc,Complex.norm_exp]
    simp
  have hxr : ‖(x : ℂ)‖<xCritical := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2
  rw [geometric_boundary_generating_eq P G g p hg hp L hL _ (by rw [hz]; exact hx.2),
    geometric_boundary_generating_eq P G g p hg hp L hL x hxr]
  exact boundaryG_circle_domination P g p hp (by unfold Stable; omega) L x ⟨hx.1.le,hx.2⟩ _ hz.le

end WP.V5.CoefficientsVolume
