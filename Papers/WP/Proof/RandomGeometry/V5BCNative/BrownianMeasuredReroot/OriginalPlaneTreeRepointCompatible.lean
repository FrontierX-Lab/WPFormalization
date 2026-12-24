import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointProfiles

/-! Record the estimates of one repointing without retaining the finite
dart types. This also makes the clock correspondence symmetric. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree

variable (n : ℕ) (x y : Input n) (R : I → I → Prop)

def time : I := visitTime (Nat.succ_pos n) x.1.1 (index n x)

def profile (u v : I) : Prop :=
  index n x ≠ 0 →
    dist ((observe n y).1.1.2 v - (observe n y).1.1.2 0)
      ((observe n x).1.2 (u, time n x) - (observe n x).1.2 (0, time n x)) ≤
      16 * scale (n + 1)

def Compatible : Prop :=
  R 0 0 ∧ (∀ u, ∃ v, R u v) ∧ (∀ v, ∃ u, R u v) ∧
  (∀ u v u' v', R u v → R u' v' →
    dist ((observe n x).1.2 (u, u')) ((observe n y).1.2 (v, v')) ≤ 14 * scale (n + 1)) ∧
  (∀ u v, R u v → profile n x y u v ∧ profile n y x v u)

theorem exists_compatible (he : Exchanges (Nat.succ_pos n) x y) : ∃ G, Compatible n x y G := by
  obtain ⟨g, ha, hb, _⟩ := he
  let h := Nat.succ_pos n
  have hc : send h g.symm y.2.1 = none := by rw [← ha, send_inverse]
  refine ⟨Carries h g, carries_root h g, carries_exists h g, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨u, hu⟩ := carries_exists h g.symm v
    exact ⟨u, carries_symm h g.symm hu⟩
  · exact fun _ _ _ _ h₁ h₂ => carries_error h g h₁ h₂
  · intro u v huv
    exact ⟨fun hi => profile_error h g _ hi (by rw [index, Equiv.apply_symm_apply, hb]) huv,
      fun hi => profile_error h g.symm _ hi (by rw [index, Equiv.apply_symm_apply, hc])
        (carries_symm h g huv)⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
