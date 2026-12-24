import Papers.WP.Proof.Topology.Clutching.CircleWindingNormalization
import Papers.WP.Proof.Topology.RelativeHomeomorphGerm
import Papers.WP.Proof.Topology.PlanarFramedCuffTransport

/-! A compactly supported change of planar frame cannot reverse a local complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

private theorem no_square_boundary (g : ℂ → ℂ) (hc : Continuous g) (hn : ∀ z, g z ≠ 0)
    (R : ℝ) (he : ∀ z : Circle, g (R • (z : ℂ)) = (z : ℂ) * z) : False := by
  let f : C(ClosedDisk, ℂ) := ⟨fun z => g (R • z.val), by fun_prop⟩
  have h := nonzero_disk_gauge_winding_zero f (fun _ => hn _)
  have hh : boundaryMap (phaseMap f (fun _ => hn _)) =
      ContinuousMap.id Circle * ContinuousMap.id Circle := by
    ext z
    change (phase (g (R • (z : ℂ))) (hn _) : ℂ) = ((z * z : Circle) : ℂ)
    rw [phase_coe, he, Circle.coe_mul, norm_mul, Circle.norm_coe]
    simp
  rw [hh, winding_normalizedLoop_mul, winding_normalizedLoop_id] at h
  norm_num at h

theorem not_reflected (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K)
    (hh : EqOn H id Kᶜ) (p q : ℂ)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (p + z) = q + conj z) : False := by
  let g (z : ℂ) := if z = 0 then 1 else (H (p+z) - H (p + -z)) / (2 * conj z)
  have h₀ : g =ᶠ[𝓝 0] fun _ => 1 := by
    have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
    filter_upwards [he, ht.eventually he] with z hz hm
    by_cases h : z = 0
    · simp [g,h]
    · have hne : conj z ≠ 0 := by simp [h]
      dsimp only [g]
      rw [ite_eq_right h, hz, hm, map_neg]
      exact (div_eq_one_iff_eq (by exact mul_ne_zero (by norm_num) hne)).mpr (by ring)
  have hg (z : ℂ) (hz : z ≠ 0) : g z = (H (p+z) - H (p + -z)) / (2 * conj z) :=
    ite_eq_right hz
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases h : z = 0
    · subst z
      exact continuousAt_const.congr h₀.symm
    · have heq : g =ᶠ[𝓝 z] fun w => (H (p+w) - H (p + -w)) / (2 * conj w) :=
        (eventually_ne_nhds h).mono fun w hw => hg w hw
      refine ContinuousAt.congr ?_ heq.symm
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [h])
  have hn (z : ℂ) : g z ≠ 0 := by
    by_cases h : z = 0
    · simp [g,h]
    rw [hg z h]
    refine div_ne_zero (sub_ne_zero.mpr ?_) (by simp [h])
    intro heq
    have hn' := add_left_cancel (H.injective heq)
    have hw : (2:ℂ) * z = 0 := by linear_combination hn'
    exact h ((mul_eq_zero.mp hw).resolve_left (by norm_num))
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall p
  let R := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right r 0]
  have hrR : r < R := by dsimp [R]; linarith [le_max_left r 0]
  apply no_square_boundary g hcont hn R
  intro z
  let w := R • (z : ℂ)
  have hw : ‖w‖ = R := by
    dsimp only [w]
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hR.le, mul_one]
  have hf (u : ℂ) (hu : ‖u‖ = R) : H (p + u) = p + u := by
    apply hh
    intro h
    have h' := mem_closedBall.mp (hr h)
    rw [dist_eq_norm, add_sub_cancel_left, hu] at h'
    exact hrR.not_ge h'
  have hnw : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hR)
  change g w = _
  rw [hg w hnw, hf w hw, hf (-w) ((norm_neg w).trans hw)]
  rw [div_eq_iff (by simp [hnw])]
  dsimp only [w]
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]
  have hz : (z : ℂ) * (z⁻¹ : Circle) = 1 := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  linear_combination -2 * (R : ℂ) * (z : ℂ) * hz

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
