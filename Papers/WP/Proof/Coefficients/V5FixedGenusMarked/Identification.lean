import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Normalization
import Papers.WP.Proof.Volumes.FixedGenusNormalization

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusMarked
open WP.External WP.Task2.CoefficientsWindows

/-- The geometric coefficient is the literal Taylor coefficient of the marked
numerical series under the original common WP realization. -/
lemma marked_coefficient_eq_taylor (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p j : ℕ) (hs : Stable g p) :
    fixedGenusMarkedCoefficient P G g p j =
      realCoeff (iteratedDeriv p (Phi P g)) j := by
  rw [fixedGenusMarkedCoefficient, ite_eq_left (stable_extra_cusps g p j hs),
    WP.Geometry.cuspVolume_eq_volumeModel P G g (j + p) (stable_extra_cusps g p j hs),
    WP.FixedGenus.derivative_coefficient_volume]

end WP.V5.Stage1.FixedGenusMarked
