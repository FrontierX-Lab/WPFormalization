import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenUnitSource

/-! Physical compact-test Dirichlet energy for a genuine smooth function
on the original quotient, using the same polarized field as the Green source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- The squared native physical gradient of a smooth quotient test. -/
def smoothTestDirichletDensity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) : OrbitSurface Γ → ℝ :=
  quotientGradientPair Γ univ v v
    (fun z _ => (hv z).differentiableAt (by norm_num))
    (fun z _ => (hv z).differentiableAt (by norm_num))

theorem smoothTestDirichletDensity_projection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) (z : ℍ) :
    smoothTestDirichletDensity Γ v hv (OrbitSurface.projection Γ z) =
      complexGradientDensity (realComplexLift Γ v) z := by
  unfold smoothTestDirichletDensity
  rw [quotientGradientPair_projection Γ univ v v _ _ z (mem_univ _)]
  simp only [complexGradientDensity, pow_two]

theorem smoothTestDirichletDensity_nonneg
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) (q : OrbitSurface Γ) :
    0 ≤ smoothTestDirichletDensity Γ v hv q := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [smoothTestDirichletDensity_projection]
  unfold complexGradientDensity
  positivity

theorem smoothTestDirichletDensity_continuous
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    Continuous (smoothTestDirichletDensity Γ v hv) := by
  let F := realComplexLift Γ v
  let W := UpperHalfPlane.coe '' (univ : Set ℍ)
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_univ
  have hDiff : ContDiffOn ℝ 1 F W := by
    rintro _ ⟨z,_,rfl⟩
    exact (hv z).contDiffWithinAt
  have hD : Continuous (fun z : ℍ => fderiv ℝ F (z : ℂ)) :=
    (hDiff.continuousOn_fderiv_of_isOpen hW le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe (fun z => ⟨z,mem_univ _,rfl⟩)
  have hC : Continuous (fun z : ℍ => complexGradientDensity F z) :=
    (UpperHalfPlane.continuous_im.pow 2).mul
      (((hD.clm_apply continuous_const).pow 2).add ((hD.clm_apply continuous_const).pow 2))
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, smoothTestDirichletDensity_projection] using hC

/-- The physical smooth-test energy on the entire original quotient. -/
def smoothTestDirichletEnergy
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (v : OrbitSurface Γ → ℝ) (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (smoothTestDirichletDensity Γ v hv q) ∂OrbitSurface.area Γ

/-- The original vector pairing is bounded by the two physical gradient
magnitudes on the same punctured quotient. -/
theorem green_smooth_test_gradient_pair_abs_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ)
    (u v : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ))
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) :
    let X := quotientGradientPair Γ (U \ {o}) u v
      (fun z hz => (hHarmonic z hz).1.differentiableAt (by norm_num))
      (fun z _ => (hv z).differentiableAt (by norm_num))
    |X q| ≤ greenGradientNorm Γ U o u hHarmonic q * Real.sqrt (smoothTestDirichletDensity Γ v hv q) := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  dsimp only
  rw [quotientGradientPair_projection Γ (U \ {o}) u v _ _ z hq,
    greenGradientNorm_projection Γ U o u hHarmonic z hq, smoothTestDirichletDensity_projection]
  unfold complexGradientDensity
  let A := fderiv ℝ (realComplexLift Γ u) (z : ℂ) 1
  let B := fderiv ℝ (realComplexLift Γ u) (z : ℂ) Complex.I
  let C := fderiv ℝ (realComplexLift Γ v) (z : ℂ) 1
  let D := fderiv ℝ (realComplexLift Γ v) (z : ℂ) Complex.I
  change |z.im ^ 2 * (A * C + B * D)| ≤
    Real.sqrt (z.im ^ 2 * (A ^ 2 + B ^ 2)) * Real.sqrt (z.im ^ 2 * (C ^ 2 + D ^ 2))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simp only [sq_abs, mul_pow, Real.sq_sqrt (show 0 ≤ z.im ^ 2 * (A ^ 2 + B ^ 2) by positivity),
    Real.sq_sqrt (show 0 ≤ z.im ^ 2 * (C ^ 2 + D ^ 2) by positivity)]
  have h := mul_le_mul_of_nonneg_left
    (show (A * C + B * D)^2 ≤ (A^2 + B^2) * (C^2 + D^2) by
      nlinarith only [sq_nonneg (A * D - B * C)])
    (sq_nonneg (z.im^2))
  convert h using 1
  ring

end WP.V5.Local.ConformalWitness.AnchoredHull
