import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCompactGreen
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! Green symmetry and positivity of the actual compact quotient
Laplacian graph, using the original smooth L² representatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups Topology ComplexConjugate

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem inner_toLp_quotient_green
    (u v w : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v)
    (hC : HasCompactSupport u) (hw : MemLp w 2 (ActualPDE.surfaceArea Γ))
    (hDiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ v z = w (OrbitSurface.projection Γ z)) :
    inner ℂ (hu.2.toLp u) (hw.toLp w) =
      ∫ z in OrbitSurface.fundamentalDomain Γ,
        hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ v) z := by
  rw [MeasureTheory.L2.inner_def, ← quotient_compact_green Γ u v w hu hv hC hw.aestronglyMeasurable hDiff]
  apply integral_congr_ae
  filter_upwards [hu.2.coeFn_toLp,hw.coeFn_toLp] with x hx hy
  simp only [hx,hy,RCLike.inner_apply,mul_comm]

private theorem hyperbolicGradientPair_conj (u v : ℂ → ℂ) (z : ℍ) :
    conj (hyperbolicGradientPair u v z) = hyperbolicGradientPair v u z := by
  simp only [hyperbolicGradientPair,map_mul,Complex.conj_ofReal,gradientPair_conj]

/-- The symmetry of the same compact physical differential graph. -/
theorem compactCoreGraph_green_symmetry (p q : H Γ × H Γ)
    (hp : p ∈ compactCoreGraph Γ) (hq : q ∈ compactCoreGraph Γ) :
    inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
  obtain ⟨u,w,hu,hw,hcu,he,hup,hwp⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ p).mp hp
  obtain ⟨v,t,hv,ht,hcv,hf,hvq,htq⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ q).mp hq
  calc
    _ = conj (inner ℂ q.1 p.2) := (inner_conj_symm ..).symm
    _ = conj (∫ z in OrbitSurface.fundamentalDomain Γ,
        hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ v) (ActualPDE.zeroExtendedLift Γ u) z) := by
      rw [← hvq,← hwp,inner_toLp_quotient_green Γ v u w hv hu hcv hw he]
    _ = ∫ z in OrbitSurface.fundamentalDomain Γ,
        hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ v) z := by
      rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun z => hyperbolicGradientPair_conj _ _ z)
    _ = _ := by rw [← hup,← htq,inner_toLp_quotient_green Γ u v t hu hv hcu ht hf]

private theorem hyperbolicGradientPair_diag (u : ℂ → ℂ) (z : ℍ) :
    hyperbolicGradientPair u u z = ((hyperbolicGradientPair u u z).re : ℂ) ∧
      0 ≤ (hyperbolicGradientPair u u z).re := by
  constructor
  · apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im,hyperbolicGradientPair,Complex.mul_im,Complex.ofReal_re,
        gradientPair,Complex.add_im,Complex.conj_im,Complex.conj_re]
      ring
  · simp only [hyperbolicGradientPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact mul_nonneg (sq_nonneg _) (gradientPair_self_nonneg _)

/-- The positive sign convention on the actual compact quotient graph. -/
theorem compactCoreGraph_green_nonnegative (p : H Γ × H Γ) (hp : p ∈ compactCoreGraph Γ) :
    0 ≤ (inner ℂ p.1 p.2).re := by
  obtain ⟨u,w,hu,hw,hcu,he,hup,hwp⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ p).mp hp
  rw [← hup,← hwp,inner_toLp_quotient_green Γ u u w hu hu hcu hw he]
  let U := ActualPDE.zeroExtendedLift Γ u
  let energy (z : ℍ) := (hyperbolicGradientPair U U z).re
  have heq : hyperbolicGradientPair U U = fun z => (energy z : ℂ) :=
    funext fun z => (hyperbolicGradientPair_diag U z).1
  change 0 ≤ (∫ z in OrbitSurface.fundamentalDomain Γ, hyperbolicGradientPair U U z).re
  rw [heq,integral_complex_ofReal,Complex.ofReal_re]
  exact integral_nonneg fun z => (hyperbolicGradientPair_diag U z).2

end WP.V5.Task2.CriticalMoving.ActualOperator
