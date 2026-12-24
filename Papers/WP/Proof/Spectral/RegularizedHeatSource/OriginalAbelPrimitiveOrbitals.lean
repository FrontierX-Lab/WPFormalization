import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Mathlib.Analysis.Normed.Group.Tannery

/-! The original primitive and repetition sum for physical Abel tests,
with exact domination by a positive-time original geodesic Gaussian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Primitive geodesics and their positive repetitions in the fixed
original normalization for an ordinary compact Abel test. -/
def originalAbelPrimitiveTrace (f : ℝ→ℝ) : ℝ :=
  ∑' p : Classes.Primitive Γ×ℕ, Classes.length Γ p.1 /
    Real.sinh ((((p.2:ℝ)+1)*Classes.length Γ p.1)/2)*f (((p.2:ℝ)+1)*Classes.length Γ p.1)

private def physicalLength (p : Classes.Primitive Γ×ℕ) : ℝ := ((p.2:ℝ)+1)*Classes.length Γ p.1
private def orbitWeight (p : Classes.Primitive Γ×ℕ) : ℝ :=
  Classes.length Γ p.1/Real.sinh (physicalLength Γ p/2)
private def orbitalGaussianTest (t x : ℝ) : ℝ :=
  Real.exp (-t/4)*(Real.exp (-x^2/(4*t))/Real.sqrt (4*Real.pi*t))

private theorem orbitWeight_nonneg (p : Classes.Primitive Γ×ℕ) : 0≤orbitWeight Γ p := by
  have hl := Classes.length_pos Γ p.1
  unfold orbitWeight
  exact div_nonneg hl.le (Real.sinh_pos_iff.mpr (by unfold physicalLength; positivity)).le

private theorem original_orbital_term_real (t : ℝ) (ht : 0<t) (p : Classes.Primitive Γ×ℕ) :
    cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) (t:ℂ) p.2 =
      ((orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p)):ℝ) := by
  rw [cutoffHeatRepetition,geodesic_heat_kernel_of_real ht]
  dsimp only [orbitWeight,orbitalGaussianTest,physicalLength]
  simp only [sub_zero,mul_one]
  rw [show -t/4-(((p.2:ℝ)+1)*Classes.length Γ p.1)^2/(4*t)=
    -t/4+(-(((p.2:ℝ)+1)*Classes.length Γ p.1)^2/(4*t)) by ring,Real.exp_add]
  push_cast
  ring

/-- The exact unit-parameter orbital Gaussian provides an absolute
majorant for the original compact trace over every primitive repetition. -/
theorem original_abel_primitive_gaussian_majorant (hArea : OrbitSurface.area Γ univ≠⊤)
    (t : ℝ) (ht : 0<t) :
    ∃ B≥0,∀ (f : ℝ→ℝ) (A : ℝ),0≤A →
      (∀ x>0,|f x|≤A*Real.exp (-x^2/(4*t))) → |originalAbelPrimitiveTrace Γ f|≤A*B := by
  let I := Classes.Primitive Γ×ℕ
  let g (p : I) := orbitWeight Γ p*Real.exp (-(physicalLength Γ p)^2/(4*t))
  let c := Real.sqrt (4*Real.pi*t)/Real.exp (-t/4)
  have hc : 0<c := by dsimp [c]; positivity
  let F (p : I) := cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) (t:ℂ) p.2
  have hF : Summable F := full_orbital_heat_summable Γ hArea (t:ℂ) (by simpa using ht)
  have hG : Summable g := by
    apply (hF.norm.mul_left c).congr
    intro p
    rw [show F p=((orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p)):ℝ) from
      original_orbital_term_real Γ t ht p,Complex.norm_of_nonneg]
    · dsimp [c,g,orbitalGaussianTest]
      field_simp [show Real.sqrt (4*Real.pi*t)≠0 from (by positivity : 0<Real.sqrt (4*Real.pi*t)).ne',
        (Real.exp_pos (-t/4)).ne']
    · exact mul_nonneg (orbitWeight_nonneg Γ p) (by unfold orbitalGaussianTest; positivity)
  have hg₀ (p : I) : 0≤g p := mul_nonneg (orbitWeight_nonneg Γ p) (Real.exp_pos _).le
  refine ⟨∑' p,g p,tsum_nonneg hg₀,?_⟩
  intro f A hA hf
  let s (p : I) := orbitWeight Γ p*f (physicalLength Γ p)
  have hg (p : I) : ‖s p‖≤A*g p := by
    rw [show s p=orbitWeight Γ p*f (physicalLength Γ p) from rfl,norm_mul,
      Real.norm_of_nonneg (orbitWeight_nonneg Γ p),Real.norm_eq_abs]
    have hl := Classes.length_pos Γ p.1
    have he := mul_le_mul_of_nonneg_left (hf (physicalLength Γ p) (by unfold physicalLength; positivity))
      (orbitWeight_nonneg Γ p)
    exact he.trans_eq (by dsimp [g]; ring)
  have hS : Summable s := (hG.mul_left A).of_norm_bounded hg
  change ‖∑' p,s p‖≤A*∑' p,g p
  rw [←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hS.norm).trans (hS.norm.tsum_le_tsum hg (hG.mul_left A))

/-- The exact same compact Gaussian Abel functions converge along the
full original primitive geodesic and repetition series. -/
theorem original_abel_primitive_gaussian_limit (hArea : OrbitSurface.area Γ univ≠⊤)
    (t : ℝ) (ht : 0<t) (f : ℕ→ℝ→ℝ)
    (hLimit : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (orbitalGaussianTest t x)))
    (B : ℝ) (hB : 0≤B) (h₀ : ∀ m x,0≤f m x)
    (hDom : ∀ m x,f m x≤B*Real.exp (-x^2/(4*t))) :
    Tendsto (fun m => originalAbelPrimitiveTrace Γ (f m)) atTop
      (𝓝 ((actualHeatOrbitalTail Γ (fun _ => 0) (t:ℂ)).re)) := by
  let I := Classes.Primitive Γ×ℕ
  let F (p : I) := cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) (t:ℂ) p.2
  let A := B*Real.sqrt (4*Real.pi*t)/Real.exp (-t/4)
  have hF : Summable F := full_orbital_heat_summable Γ hArea (t:ℂ) (by simpa using ht)
  have hD : ∀ᶠ m in atTop,∀ p : I, ‖orbitWeight Γ p*f m (physicalLength Γ p)‖≤A*‖F p‖ :=
    Eventually.of_forall fun m p => by
      have hW := orbitWeight_nonneg Γ p
      rw [Real.norm_of_nonneg (mul_nonneg hW (h₀ m _)),
        show F p=((orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p)):ℝ) from
          original_orbital_term_real Γ t ht p,Complex.norm_of_nonneg]
      · refine (mul_le_mul_of_nonneg_left (hDom m _) hW).trans_eq ?_
        dsimp [A,orbitalGaussianTest]
        field_simp [show Real.sqrt (4*Real.pi*t)≠0 from (by positivity : 0<Real.sqrt (4*Real.pi*t)).ne',
          (Real.exp_pos (-t/4)).ne']
      · exact mul_nonneg hW (by unfold orbitalGaussianTest; positivity)
  have h := tendsto_tsum_of_dominated_convergence (hF.norm.mul_left A)
    (fun p => (hLimit (physicalLength Γ p)).const_mul (orbitWeight Γ p)) hD
  have hRe (p : I) : (F p).re=orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p) := by
    rw [show F p=((orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p)):ℝ) from
      original_orbital_term_real Γ t ht p,Complex.ofReal_re]
  have hRead : (actualHeatOrbitalTail Γ (fun _ => 0) (t:ℂ)).re =
      ∑' p : I,orbitWeight Γ p*orbitalGaussianTest t (physicalLength Γ p) := by
    change Complex.reCLM (∑' p,F p)=_
    rw [Complex.reCLM.map_tsum hF]
    exact tsum_congr hRe
  rw [hRead]
  exact h

end WP.V5.Stage1.RegularizedHeat
