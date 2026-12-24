import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! Harnack comparison for nonnegative harmonic functions in the actual
Euclidean charts, using the verified Poisson formula. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Metric Filter InnerProductSpace MeasureTheory
open scoped Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

theorem harmonic_half_disk_harnack {f : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : HarmonicOnNhd f (closedBall c R))
    (hPos : ∀ z ∈ sphere c R, 0 ≤ f z) (hw : w ∈ ball c (R / 2)) :
    (1 / 3 : ℝ) * f c ≤ f w ∧ f w ≤ 3 * f c := by
  have hw' : w ∈ ball c R := ball_subset_ball (by linarith) hw
  have hAbs : |R| = R := abs_of_pos hR
  have hwS : w ∉ sphere c |R| := by
    intro h
    have hOne := mem_ball.mp hw'
    have hTwo := mem_sphere.mp h
    rw [hAbs] at hTwo
    exact hOne.ne hTwo
  let k : ℂ → ℝ := Complex.re ∘ herglotzRieszKernel c w
  have hfC : ContinuousOn f (sphere c |R|) :=
    hf.continuousOn.mono (by rw [hAbs]; exact sphere_subset_closedBall)
  have hkC : ContinuousOn k (sphere c |R|) := Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere hwS)
  have hfI : CircleIntegrable f c R := hfC.circleIntegrable'
  have hkI : CircleIntegrable (k • f) c R := (hkC.smul hfC).circleIntegrable'
  have hCenter : Real.circleAverage f c R = f c := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    rwa [hAbs]
  have hPoint : Real.circleAverage (k • f) c R = f w :=
    hf.circleAverage_re_herglotzRieszKernel_smul hw'
  have hNW : ‖w - c‖ < R / 2 := mem_ball_iff_norm.mp hw
  have hK (z : ℂ) (hz : z ∈ sphere c |R|) : (1 / 3 : ℝ) ≤ k z ∧ k z ≤ 3 := by
    rw [hAbs] at hz
    have hLo : (1 / 3 : ℝ) ≤ (R - ‖w - c‖) / (R + ‖w - c‖) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have hHi : (R + ‖w - c‖) / (R - ‖w - c‖) ≤ 3 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
    exact ⟨hLo.trans (le_re_herglotzRieszKernel hz hw'),
      (re_herglotzRieszKernel_le hz hw').trans hHi⟩
  have hL : Real.circleAverage ((1 / 3 : ℝ) • f) c R ≤ Real.circleAverage (k • f) c R :=
    Real.circleAverage_mono (hfI.smul (1 / 3 : ℝ)) hkI (fun z hz =>
    mul_le_mul_of_nonneg_right (hK z hz).1 (hPos z (hAbs ▸ hz)))
  have hU : Real.circleAverage (k • f) c R ≤ Real.circleAverage ((3 : ℝ) • f) c R :=
    Real.circleAverage_mono hkI (hfI.smul (3 : ℝ)) (fun z hz =>
    mul_le_mul_of_nonneg_right (hK z hz).2 (hPos z (hAbs ▸ hz)))
  rw [Real.circleAverage_smul, hCenter, hPoint] at hL
  rw [Real.circleAverage_smul, hCenter, hPoint] at hU
  exact ⟨hL, hU⟩

/-- The Harnack-chain comparison is uniform along an exhaustion. For each
compact local disk only eventual harmonicity and nonnegativity are required. -/
theorem eventual_harmonic_harnack_chain (D : Set ℂ) (hD : IsPreconnected D)
    (u : ℕ → ℂ → ℝ)
    (hLocal : ∀ x ∈ D, ∃ R : ℝ, 0 < R ∧ closedBall x R ⊆ D ∧
      ∀ᶠ n in atTop, HarmonicOnNhd (u n) (closedBall x R) ∧ ∀ z ∈ sphere x R, 0 ≤ u n z)
    (p : ℂ) (hp : p ∈ D) :
    ∀ q ∈ D, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * u n p ≤ u n q := by
  let H (x y : ℂ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * u n x ≤ u n y
  have hTrans {x y z : ℂ} (hxy : H x y) (hyz : H y z) : H x z := by
    obtain ⟨c, hc, hC⟩ := hxy
    obtain ⟨d, hd, hD⟩ := hyz
    refine ⟨d * c, mul_pos hd hc, ?_⟩
    filter_upwards [hC, hD] with n hCn hDn
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hCn hd.le).trans hDn
  have hAround (x : ℂ) (hx : x ∈ D) : ∃ R : ℝ, 0 < R ∧ ball x R ⊆ D ∧
      ∀ y ∈ ball x R, H x y ∧ H y x := by
    obtain ⟨R, hR, hSub, hEvent⟩ := hLocal x hx
    refine ⟨R / 2, by positivity, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hSub, ?_⟩
    intro y hy
    have hC : ∀ᶠ n in atTop, (1 / 3 : ℝ) * u n x ≤ u n y ∧ u n y ≤ 3 * u n x := by
      filter_upwards [hEvent] with n hn
      exact harmonic_half_disk_harnack hR hn.1 hn.2 hy
    refine ⟨⟨1 / 3, by norm_num, hC.mono fun _ hn => hn.1⟩, 1 / 3, by norm_num, ?_⟩
    filter_upwards [hC] with n hn
    linarith only [hn.2]
  let S := {x : ℂ | x ∈ D ∧ H p x}
  let T := {x : ℂ | x ∈ D ∧ ¬ H p x}
  have hSOpen : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hpx⟩
    obtain ⟨r, hr, hSub, hB⟩ := hAround x hx
    exact ⟨r, hr, fun _ hy => ⟨hSub hy, hTrans hpx (hB _ hy).1⟩⟩
  have hTOpen : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hpx⟩
    obtain ⟨r, hr, hSub, hB⟩ := hAround x hx
    exact ⟨r, hr, fun _ hy => ⟨hSub hy, fun hpy => hpx (hTrans hpy (hB _ hy).2)⟩⟩
  have hCover : D ⊆ S ∪ T := by
    intro x hx
    by_cases h : H p x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hpS : p ∈ D ∩ S := ⟨hp, hp, ⟨1, one_pos, Filter.Eventually.of_forall (by simp)⟩⟩
  intro q hq
  change H p q
  by_contra hn
  have hqT : q ∈ D ∩ T := ⟨hq, hq, hn⟩
  obtain ⟨x, _, hxS, hxT⟩ := hD S T hSOpen hTOpen hCover ⟨p, hpS⟩ ⟨q, hqT⟩
  exact hxT.2 hxS.2

end WP.V5.Local.ConformalWitness.AnchoredHull
