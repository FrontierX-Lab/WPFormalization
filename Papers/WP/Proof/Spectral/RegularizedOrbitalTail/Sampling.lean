import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Genuine positive-period Gaussian Riemann sums. The constant is uniform
as the actual primitive period tends to zero; no systole bound is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped BigOperators
namespace WP.V5.Stage1.OrbitalGaussian
open Real Set MeasureTheory

lemma gaussian_antitone (a : ℝ) (ha : 0<a) :
    AntitoneOn (fun x : ℝ=>Real.exp (-a*x^2)) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have hsq : x^2≤y^2 := sq_le_sq₀ hx hy |>.mpr hxy
  exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr ha.le)

lemma gaussian_period_sampling (a ell : ℝ) (ha : 0<a) (hell : 0<ell) :
    Summable (fun n : ℕ=>ell*Real.exp (-a*(((n : ℝ)+1)*ell)^2)) ∧
    (∑'n : ℕ,ell*Real.exp (-a*(((n : ℝ)+1)*ell)^2))≤Real.sqrt (Real.pi/a)/2 := by
  let b : ℝ := a*ell^2
  have hb : 0<b := by dsimp [b];positivity
  let f : ℝ→ℝ := fun x=>Real.exp (-b*x^2)
  have hanti : AntitoneOn f (Ici (0 : ℝ)) := gaussian_antitone b hb
  have hi : IntegrableOn f (Ioi (0 : ℝ)) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hn : ∀x∈Ioi (0 : ℝ),0≤f x := fun x _=>(Real.exp_pos _).le
  have hs0 : Summable (fun n : ℕ=>f (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi_zero hi hn
  have hsN : Summable (fun n : ℕ=>f ((n+1 : ℕ) : ℝ)) :=
    hs0.comp_injective (i := fun n : ℕ=>n+1) (fun _ _ h=>Nat.add_right_cancel h)
  have hs : Summable (fun n : ℕ=>f ((n : ℝ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hsN
  have he (n : ℕ) : ell*Real.exp (-a*(((n : ℝ)+1)*ell)^2)=ell*f (n+1) := by
    dsimp [f,b]
    congr 2
    ring
  have hid : ell*(Real.sqrt (Real.pi/b)/2)=Real.sqrt (Real.pi/a)/2 := by
    dsimp [b]
    rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul ha.le,Real.sqrt_sq_eq_abs,abs_of_pos hell,
      Real.sqrt_div Real.pi_pos.le]
    field_simp [hell.ne',(Real.sqrt_pos.mpr ha).ne']
  have heq : (fun n : ℕ=>ell*Real.exp (-a*(((n : ℝ)+1)*ell)^2)) =
      (fun n : ℕ=>ell*f (n+1)) := funext he
  rw [heq]
  constructor
  · exact hs.mul_left ell
  · rw [tsum_mul_left]
    have hh:=mul_le_mul_of_nonneg_left (hanti.tsum_add_one_le_integral hi hn) hell.le
    rw [integral_gaussian_Ioi] at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh.trans_eq hid

/-- All repetitions beyond B have a Gaussian tail with constant independent
of the positive primitive period. This is an OWN numerical lemma, not a field. -/
theorem gaussian_long_repetitions (c ell B : ℝ) (hc : 0<c) (hell : 0<ell) (hB : 0≤B) :
    let g : ℕ→ℝ := fun n=>if B≤((n : ℝ)+1)*ell then
      ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0
    Summable g ∧ (∑'n : ℕ,g n)≤
      (Real.sqrt (Real.pi/(c/2))/2)*Real.exp (-(c/2)*B^2) := by
  dsimp only
  let g : ℕ→ℝ := fun n=>if B≤((n : ℝ)+1)*ell then
    ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0
  let h : ℕ→ℝ := fun n=>Real.exp (-(c/2)*B^2)*
    (ell*Real.exp (-(c/2)*(((n : ℝ)+1)*ell)^2))
  have hs:=gaussian_period_sampling (c/2) ell (half_pos hc) hell
  have hh : Summable h := hs.1.mul_left _
  have hg0 (n : ℕ) : 0≤g n := by dsimp [g];split_ifs <;>positivity
  have hle (n : ℕ) : g n≤h n := by
    dsimp [g,h]
    split_ifs with hn
    · have hu : 0≤((n : ℝ)+1)*ell := by positivity
      have hsq : B^2≤(((n : ℝ)+1)*ell)^2 := (sq_le_sq₀ hB hu).mpr hn
      have he : Real.exp (-c*(((n : ℝ)+1)*ell)^2)≤
          Real.exp (-(c/2)*B^2)*Real.exp (-(c/2)*(((n : ℝ)+1)*ell)^2) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hm:=mul_le_mul_of_nonneg_left he hell.le
      nlinarith only [hm]
    · positivity
  have hg : Summable g := hh.of_nonneg_of_le hg0 hle
  refine ⟨hg,?_⟩
  change (∑'n,g n)≤_
  calc
    _ ≤ ∑'n,h n := hg.tsum_le_tsum hle hh
    _ = Real.exp (-(c/2)*B^2)*(∑'n : ℕ,ell*Real.exp (-(c/2)*(((n : ℝ)+1)*ell)^2)) := tsum_mul_left
    _ ≤ Real.exp (-(c/2)*B^2)*(Real.sqrt (Real.pi/(c/2))/2) :=
      mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le
    _ = _ := by ring

end WP.V5.Stage1.OrbitalGaussian
