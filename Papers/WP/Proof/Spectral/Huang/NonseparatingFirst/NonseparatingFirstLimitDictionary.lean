import Papers.WP.Proof.Spectral.Huang.Classical.NumericalNonseparatingFirst

noncomputable section
universe u v
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.External Filter
open scoped Topology

/-- Same G, physical x,x, and original g: no coefficient or limit is used
in the pointwise geometry-to-numerical dictionary. -/
lemma actual_nonseparating_kernel_eq_numerical {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(g n:ℕ)(hg:3 ≤ g)(x:ℝ)(hx:0 ≤ x) :
    huangNonseparatingKernel G g n x=numericalNonseparatingKernel P g n x := by
  unfold huangNonseparatingKernel numericalNonseparatingKernel
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G (g-1) (n+2) _
    (by unfold Stable;omega) (by
      intro i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simpa only [Fin.append_left] using (le_refl (0:ℝ))
      · simpa only [Fin.append_right] using hx),
    Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]

/-- The independently known numerical limit is now transported to the SAME
supplied geometric volume kernel; only its eventual stable genera are used. -/
theorem actual_nonseparating_first_residual_limit {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ)(x:ℝ)(hx:0 ≤ x) :
    Tendsto (fun g:ℕ => (g:ℝ)*
      (huangNonseparatingKernel G g n x-firstBoundaryProfile x^2))
      atTop (𝓝 (firstNonseparatingValue n x)) := by
  apply (numerical_nonseparating_first_residual_limit P n x hx).congr'
  filter_upwards [eventually_ge_atTop 3] with g hg
  rw [actual_nonseparating_kernel_eq_numerical G g n hg x hx]

end WP.V5.Spectral.NonseparatingFirstProof
