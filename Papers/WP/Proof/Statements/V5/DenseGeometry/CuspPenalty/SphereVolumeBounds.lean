import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SpherePositiveBounds
import Papers.WP.Proof.Geometry.Bridge

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.DenseGeometry
open Set Filter

theorem htsphere_volume_two_sided_proved (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 3 ≤ N →
        0 < volumeModel P 0 N ∧
        c * sphereLeadingScale N ≤ volumeModel P 0 N ∧
        volumeModel P 0 N ≤ C * sphereLeadingScale N) ∧
      (∀ G : External.WeilPeterssonGeometry.{u,v} P, ∀ N : ℕ, 3 ≤ N →
        0 < External.cuspVolume G 0 N ∧
        c * sphereLeadingScale N ≤ External.cuspVolume G 0 N ∧
        External.cuspVolume G 0 N ≤ C * sphereLeadingScale N) := by
  obtain ⟨c,C,hc,hC,h⟩ := SphereVolume.planar_all_stable_bounds P
  refine ⟨c,C,hc,hC,h,?_⟩
  intro G N hN
  rw [Geometry.cuspVolume_eq_volumeModel P G 0 N (by unfold Stable;omega)]
  exact h N hN

end WP.V5.DenseGeometry
