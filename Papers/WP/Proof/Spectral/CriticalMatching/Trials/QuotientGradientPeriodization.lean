import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCutoffPartition
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.ConformalGradientPair
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! On the original complete quotient, differentiate the actual finite local
periodization of a localized smooth test. No derivative of an infinite
sum is taken. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Function MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups Topology BigOperators ComplexConjugate ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem mobius_coe_deck (γ : Γ) (z : ℍ) :
    mobiusComplex (γ : SL(2,ℝ)) (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
  simp only [mobiusComplex,UpperHalfPlane.ofComplex_apply]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem zeroExtendedLift_coe (u : ActualPDE.Surface Γ → ℂ) (z : ℍ) :
    ActualPDE.zeroExtendedLift Γ u (z : ℂ) = u (OrbitSurface.projection Γ z) := by
  rcases z with ⟨z,hz⟩
  simp [ActualPDE.zeroExtendedLift,hz]

/-- The lift of any function on the actual quotient is deck-invariant on
the entire open upper half-plane. -/
theorem lift_comp_deck_eventuallyEq (u : ActualPDE.Surface Γ → ℂ) (γ : Γ) (z : ℍ) :
    ActualPDE.zeroExtendedLift Γ u ∘ mobiusComplex (γ : SL(2,ℝ)) =ᶠ[𝓝 (z : ℂ)]
      ActualPDE.zeroExtendedLift Γ u := by
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  let y : ℍ := ⟨w,hw⟩
  change ActualPDE.zeroExtendedLift Γ u (mobiusComplex (γ : SL(2,ℝ)) (y : ℂ)) =
    ActualPDE.zeroExtendedLift Γ u (y : ℂ)
  rw [mobius_coe_deck Γ γ y, zeroExtendedLift_coe, zeroExtendedLift_coe,
    OrbitSurface.projection_smul]

/-- Multiplying by an actual smooth cutoff supported inside the upper
half-plane extends a smooth test by zero to a smooth plane function. -/
theorem contDiff_cutoff_mul_upper_of_order {χ : ℂ → ℝ} {f : ℂ → ℂ} {n : ℕ∞ω}
    (hχ : ContDiff ℝ n χ) (hS : tsupport χ ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hf : ContDiffOn ℝ n f UpperHalfPlane.upperHalfPlaneSet) :
    ContDiff ℝ n (fun w => (χ w : ℂ) * f w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ UpperHalfPlane.upperHalfPlaneSet
  · exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
      (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz))
  · have hNot : z ∉ tsupport χ := fun h => hz (hS h)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hNot] with w hw
    have hw0 : χ w = 0 := notMem_support.mp (fun h => hw (subset_closure h))
    simp [hw0]

theorem contDiff_cutoff_mul_upper {χ : ℂ → ℝ} {f : ℂ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hS : tsupport χ ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f UpperHalfPlane.upperHalfPlaneSet) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => (χ w : ℂ) * f w) :=
  contDiff_cutoff_mul_upper_of_order hχ hS hf

/-- Exact periodization of the original mixed hyperbolic gradient.
The same original normalized cutoff is used for all summands. -/
theorem hyperbolicGradientPair_deck_sum_of_contDiff_one
    (u v : ActualPDE.Surface Γ → ℂ) (χ : ℂ → ℝ) (o : ℍ) (R : ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hS : tsupport χ ⊆ (fun z : ℍ => (z : ℂ)) '' closedBall o (R + 1))
    (hχOne : ∀ z : ℍ, dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) ≤ R →
      orbitPeriodized Γ χ (z : ℂ) = 1)
    (hU : ∀ q, u q ≠ 0 → dist q (OrbitSurface.projection Γ o) ≤ R)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) :
    let U := ActualPDE.zeroExtendedLift Γ u
    let V := ActualPDE.zeroExtendedLift Γ v
    let F := fun w => (χ w : ℂ) * U w
    (∑' γ : Γ, hyperbolicGradientPair F V (γ • z)) = hyperbolicGradientPair U V z := by
  classical
  intro U V F
  have hUpper : tsupport χ ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    obtain ⟨p,_,rfl⟩ := hS hw
    exact p.im_pos
  have hF : ContDiff ℝ 1 F :=
    contDiff_cutoff_mul_upper_of_order (hχ.of_le (by simp)) hUpper hu
  let M (γ : Γ) := mobiusComplex (γ : SL(2,ℝ))
  have hBound (p : ℍ) (hp : χ (p : ℂ) ≠ 0) : dist o p ≤ R + 1 := by
    obtain ⟨q,hq,he⟩ := hS (subset_closure hp)
    have hpq : q = p := UpperHalfPlane.coe_injective he
    subst q
    rw [dist_comm]
    exact hq
  obtain ⟨s,hs⟩ := orbitPeriodized_eventually_finite Γ χ hBound z
  have hFold : (fun w => ∑ γ ∈ s, F (M γ w)) =ᶠ[𝓝 (z : ℂ)] U := by
    filter_upwards [hs,UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw hIm
    let p : ℍ := ⟨w,hIm⟩
    have hVal (γ : Γ) : U (M γ w) = U w :=
      (lift_comp_deck_eventuallyEq Γ u γ p).self_of_nhds
    change (∑ γ ∈ s, (χ (M γ w) : ℂ) * U (M γ w)) = U w
    simp_rw [hVal]
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hZero : U w = 0
    · simp [hZero]
    · have hNonzero : u (OrbitSurface.projection Γ p) ≠ 0 := by
        simpa only [U,ActualPDE.zeroExtendedLift,dite_eq_left hIm] using hZero
      have hOne := hχOne p (hU _ hNonzero)
      have hSum : (∑ γ ∈ s, χ (M γ w)) = 1 :=
        (tsum_eq_sum hw).symm.trans hOne
      rw [hSum,Complex.ofReal_one,one_mul]
  have hDiff (γ : Γ) : DifferentiableAt ℝ (F ∘ M γ) (z : ℂ) := by
    have hM := UpperHalfPlane.analyticAt_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2,ℝ))) (by simp) z
    change AnalyticAt ℂ (M γ) (z : ℂ) at hM
    exact (hF.differentiable (by simp)).differentiableAt.comp (z : ℂ)
      (hM.differentiableAt.restrictScalars ℝ)
  have hD : fderiv ℝ U (z : ℂ) = ∑ γ ∈ s, fderiv ℝ (F ∘ M γ) (z : ℂ) := by
    rw [← hFold.fderiv_eq]
    exact fderiv_fun_sum (fun γ _ => hDiff γ)
  have hTransform (γ : Γ) :
      hyperbolicGradientPair F V (γ • z) =
        hyperbolicGradientPair (F ∘ M γ) V z := by
    have hvAt : DifferentiableAt ℝ V ((γ • z : ℍ) : ℂ) :=
      (hv.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (γ • z : ℍ).im_pos)).differentiableAt
        (by simp)
    have hh := hyperbolicGradientPair_smul (γ : SL(2,ℝ)) z
      ((hF.differentiable (by simp)).differentiableAt) hvAt
    have hVe : fderiv ℝ (V ∘ M γ) (z : ℂ) = fderiv ℝ V (z : ℂ) :=
      (lift_comp_deck_eventuallyEq Γ v γ z).fderiv_eq
    change fderiv ℝ (V ∘ mobiusComplex (γ : SL(2,ℝ))) (z : ℂ) = fderiv ℝ V (z : ℂ) at hVe
    simpa only [M,hyperbolicGradientPair,hVe,Subgroup.smul_def] using hh.symm
  have hOutside (γ : Γ) (hγ : γ ∉ s) : hyperbolicGradientPair F V (γ • z) = 0 := by
    have hZero : F ∘ M γ =ᶠ[𝓝 (z : ℂ)] (fun _ => (0 : ℂ)) := by
      filter_upwards [hs] with w hw
      simp [F,M,hw γ hγ]
    rw [hTransform,hyperbolicGradientPair,hZero.fderiv_eq,fderiv_const_apply]
    simp [gradientPair]
  rw [tsum_eq_sum hOutside,hyperbolicGradientPair,hD]
  simp_rw [hTransform,hyperbolicGradientPair,gradientPair]
  simp only [ContinuousLinearMap.sum_apply,map_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]

theorem hyperbolicGradientPair_deck_sum
    (u v : ActualPDE.Surface Γ → ℂ) (χ : ℂ → ℝ) (o : ℍ) (R : ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hS : tsupport χ ⊆ (fun z : ℍ => (z : ℂ)) '' closedBall o (R + 1))
    (hχOne : ∀ z : ℍ, dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) ≤ R →
      orbitPeriodized Γ χ (z : ℂ) = 1)
    (hU : ∀ q, u q ≠ 0 → dist q (OrbitSurface.projection Γ o) ≤ R)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v)
    (z : ℍ) :
    let U := ActualPDE.zeroExtendedLift Γ u
    let V := ActualPDE.zeroExtendedLift Γ v
    let F := fun w => (χ w : ℂ) * U w
    (∑' γ : Γ, hyperbolicGradientPair F V (γ • z)) = hyperbolicGradientPair U V z :=
  hyperbolicGradientPair_deck_sum_of_contDiff_one Γ u v χ o R hχ hS hχOne hU
    (hu.1.of_le (by simp)) (hv.1.of_le (by simp)) z

end WP.V5.Task2.CriticalMoving.ActualOperator
