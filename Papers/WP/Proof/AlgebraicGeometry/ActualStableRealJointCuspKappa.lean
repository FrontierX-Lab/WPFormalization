import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume

/-! The marked cusp determines the entire top kappa integral on the same atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


theorem cusp_identifies_kappa (w : CuspReadings) (P : WP.PsiTheory) {g n : ℕ}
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
    (Numerical.cusp P hn hs).symm.trans (Physical.cusp_volume hs (w g n hs)).2
  rw [← ht, ← hm, hv, (cohomologyData g n).wolpert, _root_.smul_pow,
    map_smul, smul_eq_mul]
  field_simp

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
