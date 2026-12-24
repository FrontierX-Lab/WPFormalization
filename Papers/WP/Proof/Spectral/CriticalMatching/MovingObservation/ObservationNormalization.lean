import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.BandIntegralAssembly
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.NormalizedObservation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ENNReal

/-- Exact actual normalized observation, expressed through the complex
integral over the SAME set and SAME area. -/
theorem actual_observation_inner_eq_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A)
    (hfin : ActualPDE.surfaceArea Γ A≠⊤)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    inner ℂ (normalizedObservationL2 Γ A hA hfin) (hu.toLp u)=
      (∫ x in A,u x ∂ActualPDE.surfaceArea Γ) *
        ((Real.sqrt ((ActualPDE.surfaceArea Γ A).toReal))⁻¹ : ℂ) := by
  rw [normalizedObservationL2,L2.inner_indicatorConstLp_eq_inner_setIntegral]
  rw [integral_congr_ae (ae_restrict_of_ae hu.coeFn_toLp)]
  simp only [RCLike.inner_apply,Complex.conj_ofReal,←Complex.ofReal_inv]

/-- When the actual band area is constant, the proved complex integral
continuity gives continuity of its literal normalized L² observation. -/
theorem actual_normalized_observation_continuous {J : Set ℝ}
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s,DiscreteTopology (Γ s)] [∀ s,IsCancelSMul (Γ s) ℍ]
    (A : ∀ s,Set (ActualPDE.Surface (Γ s))) (hA : ∀ s,MeasurableSet (A s))
    (hfin : ∀ s,ActualPDE.surfaceArea (Γ s) (A s)≠⊤)
    (u : ∀ s,ActualPDE.Surface (Γ s) → ℂ)
    (hu : ∀ s,MemLp (u s) 2 (ActualPDE.surfaceArea (Γ s)))
    (M : ℝ≥0∞) (hM : ∀ s,ActualPDE.surfaceArea (Γ s) (A s)=M)
    (hc : Continuous (fun s : J => ∫ x in A s,u s x ∂ActualPDE.surfaceArea (Γ s))) :
    Continuous (fun s : J => inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))
      ((hu s).toLp (u s))) := by
  convert hc.mul_const ((Real.sqrt M.toReal)⁻¹ : ℂ) using 1
  funext s
  rw [actual_observation_inner_eq_integral,hM]

/-- Exact complex renormalization of the actual raw state. No sign or
reality assumption on an approximation is needed. The reverse inner product
is also exactly one under Mathlib's conjugate-linear-first convention. -/
theorem actual_observation_renormalize (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A)
    (hfin : ActualPDE.surfaceArea Γ A≠⊤)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (c : ℂ) (hc : c=inner ℂ (normalizedObservationL2 Γ A hA hfin) (hu.toLp u))
    (hne : c≠0) :
    let f := fun x => c⁻¹*u x
    inner ℂ (normalizedObservationL2 Γ A hA hfin) ((hu.const_smul c⁻¹).toLp f)=1 ∧
      inner ℂ ((hu.const_smul c⁻¹).toLp f) (normalizedObservationL2 Γ A hA hfin)=1 := by
  dsimp only
  have hfirst : inner ℂ (normalizedObservationL2 Γ A hA hfin)
      ((hu.const_smul c⁻¹).toLp (fun x => c⁻¹*u x))=1 := by
    change inner ℂ (normalizedObservationL2 Γ A hA hfin) ((hu.const_smul c⁻¹).toLp (c⁻¹ • u))=1
    rw [MemLp.toLp_const_smul c⁻¹ hu,inner_smul_right,←hc,inv_mul_cancel₀ hne]
  refine ⟨hfirst,?_⟩
  rw [←inner_conj_symm,hfirst]
  simp

/-- Actual positive differential expression commutes with a complex constant.
The smoothness hypothesis is the genuine explicit C∞ raw lift. -/
theorem actual_positive_expression_const_smul (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet)
    (c : ℂ) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (fun x => c*u x) z=
      c*ActualPDE.positiveHyperbolicExpression Γ u z := by
  have he : ActualPDE.zeroExtendedLift Γ (fun x => c*u x)=c • ActualPDE.zeroExtendedLift Γ u := by
    funext w
    change ActualPDE.zeroExtendedLift Γ (fun x => c*u x) w=c*ActualPDE.zeroExtendedLift Γ u w
    delta ActualPDE.zeroExtendedLift
    by_cases hw : 0<w.im <;> simp only [hw,dite_true,dite_false,mul_zero]
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hf : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (z:ℂ) :=
    (hu.contDiffAt (hopen.mem_nhds z.im_pos)).of_le (by simp)
  delta ActualPDE.positiveHyperbolicExpression
  rw [he,InnerProductSpace.laplacian_smul c hf]
  simp only [smul_eq_mul]
  ring

/-- The original actual residual is scaled by exactly the same factor as the
state. This is an equality of actual L² norms, not an assumed error estimate. -/
theorem actual_residual_const_smul_norm (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u v : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (β : ℝ) (c : ℂ) :
    ‖(hv.const_smul c).toLp (fun x => c*v x) -
      (β:ℂ) • (hu.const_smul c).toLp (fun x => c*u x)‖=
      ‖c‖*‖hv.toLp v-(β:ℂ) • hu.toLp u‖ := by
  change ‖(hv.const_smul c).toLp (c • v)-(β:ℂ) • (hu.const_smul c).toLp (c • u)‖=_
  rw [MemLp.toLp_const_smul c hv,MemLp.toLp_const_smul c hu]
  rw [smul_comm (β:ℂ) c (hu.toLp u),←smul_sub,norm_smul]

end WP.V5.Stage1.MovingObservation
