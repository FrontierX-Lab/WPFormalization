import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameNormalization

/-! The first normalized coefficient on an original ray passes through spectral rotation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveSpectralConeActual
open PainleveVerticalActual
open scoped Matrix.Norms.Elementwise Topology

private theorem ray_branchRoot_add_rotation (k : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hα : θ + kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi) :
    branchRoot (spectralConeRay r (θ + kapaevSpectralAngle k)) =
      kapaevQuarterRotation k ^ 2 * branchRoot (spectralConeRay r θ) := by
  have h := liftedSpectralQuarter_add_rotation k r θ
  rw [liftedSpectralQuarter_eq_branchQuarter hr hθ,
    liftedSpectralQuarter_eq_branchQuarter hr hα] at h
  rw [← branchQuarter_sq, h, mul_pow, branchQuarter_sq]

/-- The principal-gauge normalized first coefficient transforms with the
same continued quarter-root and the same two rotated eigenvectors. -/
theorem tendsto_rotateActualEntireFrame_scaled_ray (k : ℤ) (x : ℂ)
    {F : ℂ → Mat2} {D : Mat2} {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hα : θ + kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi)
    (hF : Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      branchRoot z •
        (branchGaugeInv z * F z * phaseDiagonal (-infinityTheta (kapaevRotation k * x) z) - 1))
      atTop (𝓝 D)) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) (θ + kapaevSpectralAngle k)
      branchRoot z • (branchGaugeInv z * rotateActualEntireFrame k F z *
        phaseDiagonal (-infinityTheta x z) - 1)) atTop
      (𝓝 ((kapaevQuarterRotation k ^ 2) •
        (kapaevEigenvectorRotation k * D * kapaevEigenvectorRotation k))) := by
  let q := kapaevQuarterRotation k
  let J := kapaevEigenvectorRotation k
  let α := θ + kapaevSpectralAngle k
  let N (t : ℝ) :=
    let z := spectralConeRay (t ^ 2) θ
    branchGaugeInv z * F z * phaseDiagonal (-infinityTheta (kapaevRotation k * x) z)
  let R (t : ℝ) :=
    let z := spectralConeRay (t ^ 2) α
    branchGaugeInv z * rotateActualEntireFrame k F z * phaseDiagonal (-infinityTheta x z)
  have hJ : J * J = 1 := by
    simpa only [pow_two] using kapaevEigenvectorRotation_sq k
  have hQ : Tendsto (fun _ : ℝ => q ^ 2) atTop (𝓝 (q ^ 2)) := tendsto_const_nhds
  have h := hQ.smul ((hF.const_mul J).mul_const J)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hr : 0 < t ^ 2 := by positivity
  have hR : R t = J * N t * J := by
    have h' := rotateActualEntireFrame_lifted_normalization k x F hr θ
    dsimp only at h'
    simpa only [liftedSpectralGaugeInv_eq_branchGaugeInv hr hθ,
      liftedSpectralGaugeInv_eq_branchGaugeInv hr hα,
      liftedSpectralPhase_eq_infinityTheta _ hr hθ,
      liftedSpectralPhase_eq_infinityTheta _ hr hα, R, J, N, α] using h'
  change q ^ 2 • (J * (branchRoot (spectralConeRay (t ^ 2) θ) • (N t - 1)) * J) =
    branchRoot (spectralConeRay (t ^ 2) α) • (R t - 1)
  rw [hR, ray_branchRoot_add_rotation k hr hθ hα, ← smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [mul_sub, sub_mul, mul_one, hJ]

end WP.Analysis.PainleveKapaevActual
