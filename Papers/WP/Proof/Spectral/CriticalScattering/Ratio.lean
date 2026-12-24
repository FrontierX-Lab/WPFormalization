import Papers.WP.Proof.Spectral.CriticalScattering.Consequences
import Papers.WP.Proof.Spectral.ResidueRank.Regularization
import Mathlib.Analysis.Complex.RealDeriv

/-! OWN reality of the logarithmic derivative on the critical line.
Only ordinary holomorphy and the already approved actual unitary matrix
input are used. No phase/count/variation bound is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.CriticalScattering
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

lemma log_derivative_real_of_unit_norm (f : ℂ→ℂ) (r : ℝ)
    (hd : DifferentiableAt ℂ f ((1/2:ℂ)+(r:ℂ)*Complex.I))
    (hn : ∀x : ℝ, ‖f ((1/2:ℂ)+(x:ℂ)*Complex.I)‖=1) :
    (deriv f ((1/2:ℂ)+(r:ℂ)*Complex.I) /
      f ((1/2:ℂ)+(r:ℂ)*Complex.I)).im=0 := by
  let s : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  let v : ℂ := f s
  let w : ℂ := deriv f s
  let g : ℂ→ℂ := fun z=>f ((1/2:ℂ)+z*Complex.I)
  have hg : HasDerivAt g (w*Complex.I) (r:ℂ) := by
    simpa! only [one_mul,Function.comp_def,id_eq] using hd.hasDerivAt.comp (r:ℂ)
      (((hasDerivAt_id (r:ℂ)).mul_const Complex.I).const_add (1/2:ℂ))
  have hre : HasDerivAt (fun x : ℝ=>(g x).re) (w*Complex.I).re r :=
    hg.real_of_complex
  have him : HasDerivAt (fun x : ℝ=>(g x).im) (w*Complex.I).im r := by
    simpa [Complex.mul_re,Complex.mul_im] using
      (hg.const_mul (-Complex.I)).real_of_complex
  have hsum := (hre.pow 2).add (him.pow 2)
  have heq : (fun x : ℝ=>(g x).re^2+(g x).im^2)=(fun _=>1) := by
    funext x
    have hx : Complex.normSq (g x)=1 := by
      rw [Complex.normSq_eq_norm_sq]
      simp only [g,hn x,one_pow]
    simpa only [Complex.normSq_apply,pow_two] using hx
  have hz := hsum.unique (heq ▸ (hasDerivAt_const r (1:ℝ)))
  have hnum : w.im*v.re-w.re*v.im=0 := by
    dsimp [g] at hz
    change 2*v.re^(2-1)*(w*Complex.I).re+
      2*v.im^(2-1)*(w*Complex.I).im=0 at hz
    norm_num only [Nat.reduceSub,pow_one,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,add_zero] at hz
    nlinarith
  change (w/v).im=0
  rw [Complex.div_im,←sub_div,hnum,zero_div]

/-- The SAME computed scattering determinant is holomorphic and has norm1
at every point of the entire critical line, including r=0 and count=0. -/
theorem actual_scattering_determinant_critical
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (r : ℝ) :
    AnalyticAt ℂ (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I) ∧
      ‖scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)‖=1 := by
  have hh:=((actual_critical_scattering Γ C E) hE hf).1 r
  exact ⟨WP.V5.Stage1.ResidueRank.determinant_analyticAt _ _ hh.1,
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hh.2)⟩

/-- OWN logarithmic-derivative reality; it is not part of the classical
input and contains no assumption on a phase or its sign. -/
theorem actual_scattering_ratio_real
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (r : ℝ) :
    (deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I) /
      scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).im=0 := by
  exact log_derivative_real_of_unit_norm _ r
    (actual_scattering_determinant_critical Γ C E hE hf r).1.differentiableAt
    (fun x=>(actual_scattering_determinant_critical Γ C E hE hf x).2)

end WP.V5.Stage1.RegularizedHeat.CriticalScattering
