import Papers.WP.Proof.Analysis.V5Foundations.InitialHRealCatalog
import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.External.Hadamard
/-! The actual H0 genus-zero product from its own proven growth and zero catalog. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis Set MeasureTheory

lemma initial_h_norm_growth (z:ℂ) : ‖H 0 z‖≤3*Real.exp (2*Real.sqrt ‖z‖) := by
  have hb (s:ℝ) (hs:s∈Icc 0 1) :
      ‖(s:ℂ)^2*deriv X (0+z/2*(1-(s:ℂ)^2))‖≤Real.exp (2*Real.sqrt ‖z‖) := by
    have hs2 : 0 ≤ s^2 ∧ s^2 ≤ 1 := ⟨sq_nonneg _,by nlinarith [hs.1,hs.2]⟩
    have harg : ‖z/2*(1-(s:ℂ)^2)‖≤‖z‖ := by
      have hcast : z/2*(1-(s:ℂ)^2)=z*(((1-s^2)/2:ℝ):ℂ) := by push_cast;ring
      rw [hcast,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs2.2])]
      nlinarith [norm_nonneg z]
    have he := (derivX_norm_growth (z/2*(1-(s:ℂ)^2))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (by norm_num)))
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,zero_add]
    exact (mul_le_mul_of_nonneg_left he hs2.1).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) hs2.2)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun s:ℝ => (s:ℂ)^2*deriv X (0+z/2*(1-(s:ℂ)^2)))
    (fun s hs => by
      have hs' : s∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hs
      exact hb s ⟨hs'.1.le,hs'.2⟩)
  change ‖3*(∫ s:ℝ in 0..1,(s:ℂ)^2*deriv X (0+z/2*(1-(s:ℂ)^2)))‖≤_
  rw [norm_mul]
  norm_num at hi ⊢
  nlinarith [hi]

lemma initial_h_product_from_catalog (ρ:ℕ→ℝ) (hm:StrictMono ρ) (_hp:∀j,0<ρ j)
    (hall:∀z:ℂ,H 0 z=0 ↔ ∃j,z=(ρ j:ℂ))
    (hsimple:∀j,deriv (H 0) (ρ j)≠0) :
    Summable (fun j => ‖(ρ j:ℂ)‖⁻¹) ∧
      (∀z:ℂ,HasProd (fun j => 1-z/(ρ j:ℂ)) (H 0 z)) := by
  have hinj : Function.Injective (fun j => (ρ j:ℂ)) := by
    intro i j hij
    exact hm.injective (Complex.ofReal_injective hij)
  have hzero : H 0 0≠0 := by rw [H_zero,derivX_zero];exact one_ne_zero
  have hroot (j:ℕ) : H 0 (ρ j)=0 := (hall _).mpr ⟨j,rfl⟩
  have hsum := sqrt_growth_roots_reciprocal_summable (H 0) (H_differentiable 0) hzero
    3 2 (by norm_num) (by norm_num) initial_h_norm_growth _ hinj hroot hsimple
  have hprod := External.hadamard_genus_zero_of_sqrt_growth (H 0) (H_differentiable 0) hzero
    3 2 (by norm_num) (by norm_num) initial_h_norm_growth _ hinj hall hsimple
  refine ⟨hsum,?_⟩
  intro z
  simpa only [H_zero,derivX_zero,div_one] using hprod z

end WP.V5.FoundationsInitialHProof
