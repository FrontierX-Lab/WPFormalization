import Papers.WP.Proof.V5.ShortCurves.Proofs.PlanarIdentity.Core
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
namespace WP.V5.Stage1.ShortPlanarIdentity
open Set

theorem planar_genus_zero_identity_exactTypeAdapter (P : WP.PsiTheory) :
    (∀ x ∈ Ico (0 : ℝ) WP.xCritical,
      ((iteratedDeriv 2 (WP.Phi P 0)) (x : ℂ)).re = WP.inverseY x ∧
      WP.markedF P 0 1 x = ∫ y : ℝ in (0)..x, WP.inverseY y) ∧
    Summable (fun k : ℕ => WP.RandomGeometry.generalPlanarTypeWeight P k WP.xCritical) := by
  exact planar_genus_zero_identity_proved P

end WP.V5.Stage1.ShortPlanarIdentity
