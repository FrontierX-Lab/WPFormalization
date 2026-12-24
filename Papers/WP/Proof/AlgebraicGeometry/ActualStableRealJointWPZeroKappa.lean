import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspKappa

/-! The closed-surface pairing and the exact marked kappa integrals from actual mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

theorem actual_closed_pairing : ClosedPairing := by
  intro g hg
  exact (Physical.actual_cusp_volume (g := g) (n := 0) (by omega)).2

namespace Cutting


theorem actual_cusp_kappa (P : WP.PsiTheory) {g n : ℕ}
    (hn : 0 < n) (hs : WP.Stable g n) :
    geometricKappaSum g (List.replicate n 0) =
      WP.External.kappaPsiSum P g (List.replicate n 0) := by
  have ht : (cohomologyData g n).integral ((cohomologyData g n).kappa₁ ^ WP.dimension g n) /
      (WP.dimension g n).factorial = geometricKappaSum g (List.replicate n 0) := by
    simpa [mixedIntegral] using cohomologyData_transform g n (fun _ => 0) hs (by simp)
  have hm : WP.volumeModel P g n / (2 * Real.pi ^ 2) ^ WP.dimension g n =
      WP.External.kappaPsiSum P g (List.replicate n 0) := by
    have h₀ : WP.oddFactorial 0 = 1 := by norm_num [WP.oddFactorial]
    simpa [WP.volumeModel, WP.deficit, kappaPsiSum, h₀] using
      WP.mixed_transform P g (List.replicate n 0) (by simpa using hs) (by simp)
  have hv : WP.volumeModel P g n =
      (cohomologyData g n).integral ((cohomologyData g n).wpClass ^ WP.dimension g n) /
        (WP.dimension g n).factorial :=
    (Numerical.cusp P hn hs).symm.trans (Physical.actual_cusp_volume hs).2
  rw [← ht, ← hm, hv, (cohomologyData g n).wolpert, _root_.smul_pow,
    map_smul, smul_eq_mul]
  field_simp

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
