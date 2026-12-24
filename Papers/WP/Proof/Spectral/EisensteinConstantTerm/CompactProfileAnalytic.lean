import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspProfileLift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Bounded profiles supported in one actual cusp form analytic families
in the genuine quotient L² space through bounded continuous functions. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory
open scoped Topology ContDiff MatrixGroups UpperHalfPlane BoundedContinuousFunction

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem cuspProfile_continuous_from_radial (φ : ℝ → ℂ) {T : ℝ} (hT : C.height j < T)
    (hZero : ∀ y ≤ T, φ y = 0) (hφ : Continuous φ) : Continuous (cuspProfile Γ C j φ) := by
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def,cuspProfile_projection]
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases cuspProfileUpstairs_eventually_zero_or_single Γ C j φ hT hZero z with h0|⟨q,_,hq⟩
  · exact continuousAt_const.congr h0.symm
  · have hHeight : Continuous (cuspCosetHeight Γ C j q) :=
      UpperHalfPlane.continuous_im.comp ((isometry_smul ℍ (C.scaling j)⁻¹).continuous.comp
        (isometry_smul ℍ ((q.out : Γ) : SL(2,ℝ))).continuous)
    exact (hφ.comp hHeight).continuousAt.congr hq.symm

/-- Directly periodized bounded continuous radial profiles in the original
native cusp, with their literal projection values. -/
def boundedActualCuspProfile (φ : ℝ → ℂ) (T R : ℝ) (hT : C.height j < T) (hR : 0 ≤ R)
    (hZero : ∀ y ≤ T, φ y = 0) (hφ : Continuous φ) (hBd : ∀ y, ‖φ y‖ ≤ R) :
    ActualPDE.Surface Γ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨cuspProfile Γ C j φ,cuspProfile_continuous_from_radial Γ C j φ hT hZero hφ⟩
    (R+R) (by
      have hNorm (x : ActualPDE.Surface Γ) : ‖cuspProfile Γ C j φ x‖ ≤ R := by
        obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
        rw [cuspProfile_projection]
        rcases cuspProfileUpstairs_eventually_zero_or_single Γ C j φ hT hZero z with h0|⟨q,_,hq⟩
        · rw [h0.eq_of_nhds,norm_zero]
          exact hR
        · rw [hq.eq_of_nhds]
          exact hBd _
      intro x y
      change dist (cuspProfile Γ C j φ x) (cuspProfile Γ C j φ y) ≤ R+R
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hNorm x) (hNorm y)))

omit [IsCancelSMul Γ ℍ] in
private theorem boundedContinuous_exp_eval (f : ActualPDE.Surface Γ →ᵇ ℂ) (x : ActualPDE.Surface Γ) :
    NormedSpace.exp f x = Complex.exp (f x) := by
  let e : (ActualPDE.Surface Γ →ᵇ ℂ) →+* ℂ :=
    { toFun := fun u => u x, map_zero' := rfl, map_one' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hE : Continuous e := (BoundedContinuousFunction.evalCLM ℂ x).continuous
  change e (NormedSpace.exp f) = _
  rw [NormedSpace.map_exp e hE,←Complex.exp_eq_exp_ℂ]
  rfl

/-- Polynomial times exponential families built from literal bounded
quotient functions are holomorphic with values in the original L² space. -/
theorem actual_L2_polynomial_exponential_analytic [DiscreteTopology Γ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (a b ell : ActualPDE.Surface Γ →ᵇ ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => BoundedContinuousFunction.toLp 2 (ActualPDE.surfaceArea Γ) ℂ
      ((a+s • b)*NormedSpace.exp (s • ell))) s₀ := by
  let L := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) ell
  let B := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) b
  have hExp : AnalyticAt ℂ (NormedSpace.exp : (ActualPDE.Surface Γ →ᵇ ℂ) → _) (L s₀) :=
    NormedSpace.exp_analytic (L s₀)
  have hE : AnalyticAt ℂ (fun s : ℂ => NormedSpace.exp (s • ell)) s₀ :=
    hExp.comp (L.analyticAt s₀)
  have hA : AnalyticAt ℂ (fun s : ℂ => a+s • b) s₀ := analyticAt_const.add (B.analyticAt s₀)
  let P := BoundedContinuousFunction.toLp (E := ℂ) 2 (ActualPDE.surfaceArea Γ) ℂ
  exact (P.analyticAt ((a+s₀ • b)*NormedSpace.exp (s₀ • ell))).comp
    (f := fun s : ℂ => (a+s • b)*NormedSpace.exp (s • ell)) (hA.mul hE)

private theorem cuspProfile_value_of_deep (φ : ℝ → ℂ) {T : ℝ} (hT : C.height j < T)
    (hZero : ∀ y ≤ T, φ y = 0) (z : ℍ) (q : CuspCosets Γ C j) (hq : C.height j < cuspCosetHeight Γ C j q z) :
    cuspProfile Γ C j φ (OrbitSurface.projection Γ z) = φ (cuspCosetHeight Γ C j q z) := by
  rw [cuspProfile_projection,cuspProfileUpstairs]
  exact tsum_eq_single q fun r hr => hZero _ ((le_of_not_gt fun hR =>
    hr (deep_cuspCosetHeight_unique Γ C j hR hq)).trans hT.le)

omit [IsCancelSMul Γ ℍ] in
private theorem cuspProfile_value_of_shallow (φ : ℝ → ℂ) {T : ℝ} (hT : C.height j < T)
    (hZero : ∀ y ≤ T, φ y = 0) (z : ℍ)
    (hz : ∀ q : CuspCosets Γ C j, cuspCosetHeight Γ C j q z ≤ C.height j) :
    cuspProfile Γ C j φ (OrbitSurface.projection Γ z) = 0 := by
  rw [cuspProfile_projection,cuspProfileUpstairs]
  have h (q : CuspCosets Γ C j) := hZero _ ((hz q).trans hT.le)
  simp only [h,tsum_zero]

/-- Evaluate a holomorphic bounded-cusp family in the original radial
formula. The same native coset handles all three input profiles. -/
theorem boundedActualCuspProfile_polynomial_exponential_value
    (a b ell : ℝ → ℂ) (T Ra Rb Rell : ℝ) (hT : C.height j < T)
    (hRa : 0≤Ra) (hRb : 0≤Rb) (hRell : 0≤Rell)
    (ha0 : ∀ y ≤ T, a y = 0) (hb0 : ∀ y ≤ T, b y = 0) (hl0 : ∀ y ≤ T, ell y = 0)
    (ha : Continuous a) (hb : Continuous b) (hl : Continuous ell)
    (hA : ∀ y, ‖a y‖≤Ra) (hB : ∀ y, ‖b y‖≤Rb) (hL : ∀ y, ‖ell y‖≤Rell)
    (s : ℂ) (x : ActualPDE.Surface Γ) :
    let A := boundedActualCuspProfile Γ C j a T Ra hT hRa ha0 ha hA
    let B := boundedActualCuspProfile Γ C j b T Rb hT hRb hb0 hb hB
    let L := boundedActualCuspProfile Γ C j ell T Rell hT hRell hl0 hl hL
    ((A+s • B)*NormedSpace.exp (s • L)) x =
      cuspProfile Γ C j (fun y => (a y+s*b y)*Complex.exp (s*ell y)) x := by
  let φ (y : ℝ) := (a y+s*b y)*Complex.exp (s*ell y)
  have hφ0 (y : ℝ) (hy : y ≤ T) : φ y = 0 := by simp [φ,ha0 _ hy,hb0 _ hy]
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
  dsimp only
  rw [BoundedContinuousFunction.mul_apply,boundedContinuous_exp_eval]
  change (cuspProfile Γ C j a (OrbitSurface.projection Γ z) +
    s*cuspProfile Γ C j b (OrbitSurface.projection Γ z))*
      Complex.exp (s*cuspProfile Γ C j ell (OrbitSurface.projection Γ z)) = _
  by_cases h : ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z
  · obtain ⟨q,hq⟩ := h
    rw [cuspProfile_value_of_deep Γ C j a hT ha0 z q hq,
      cuspProfile_value_of_deep Γ C j b hT hb0 z q hq,
      cuspProfile_value_of_deep Γ C j ell hT hl0 z q hq,
      cuspProfile_value_of_deep Γ C j φ hT hφ0 z q hq]
  · have hShallow (q : CuspCosets Γ C j) : cuspCosetHeight Γ C j q z ≤ C.height j :=
      le_of_not_gt fun hq => h ⟨q,hq⟩
    rw [cuspProfile_value_of_shallow Γ C j a hT ha0 z hShallow,
      cuspProfile_value_of_shallow Γ C j b hT hb0 z hShallow,
      cuspProfile_value_of_shallow Γ C j φ hT hφ0 z hShallow]
    simp

#print axioms boundedActualCuspProfile
#print axioms actual_L2_polynomial_exponential_analytic
#print axioms boundedActualCuspProfile_polynomial_exponential_value

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
