import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianGerm

/-! A compactly supported plane change can be made a translation at one marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

theorem correct_one (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K)
    (hh : EqOn H id Kᶜ) (p : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ F : ℂ ≃ₜ ℂ, EqOn F id (K ∪ closedBall (H p) R)ᶜ ∧
      (∀ z, H z ∉ closedBall (H p) R → F z = H z) ∧
      (∀ᶠ z in 𝓝 p, F z = H p + (z-p)) := by
  let q := H p
  let H₀ := (Homeomorph.addLeft p).trans (H.trans (Homeomorph.subRight q))
  have he (z : ℂ) : H₀ z = H (p+z) - q := rfl
  obtain ⟨G, hG, hu⟩ := correct_zero H₀ (by rw [he, add_zero, sub_self]) hR
  let F := H.trans ((Homeomorph.subRight q).trans (G.trans (Homeomorph.addLeft q)))
  have hF (z : ℂ) : F z = q + G (H z - q) := rfl
  have hfix (z : ℂ) (hz : H z ∉ closedBall q R) : F z = H z := by
    have h₀ : H z - q ∉ ball 0 R := fun h => hz (mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (mem_ball_zero_iff.mp h).le))
    rw [hF, hG (show H z - q ∈ (ball 0 R)ᶜ from h₀), id_eq, add_sub_cancel]
  have haway : EqOn F id (K ∪ closedBall q R)ᶜ := by
    intro z hz
    have hz' : H z = z := hh (show z ∈ Kᶜ from fun h => hz (Or.inl h))
    exact (hfix _ (by rw [hz']; exact fun h => hz (Or.inr h))).trans hz'
  refine ⟨F, haway, hfix, ?_⟩
  rcases hu with hu | hu
  · have ht : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) := by
      simpa using (show ContinuousAt (fun z => z - p) p by fun_prop).tendsto
    filter_upwards [ht.eventually hu] with z hz
    rw [he, add_sub_cancel] at hz
    rw [hF, hz]
  · exfalso
    apply not_reflected F (hc.union (isCompact_closedBall q R)) haway p q
    filter_upwards [hu] with z hz
    rw [he] at hz
    rw [hF, hz]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
