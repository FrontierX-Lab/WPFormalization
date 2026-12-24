import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Insertion
import Papers.WP.Proof.Analysis.BoundaryFactorMomentCore

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma closed_root_bounds (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) :
    0≤2*Delta Y ∧ 2*Delta Y≤Real.pi^2/2 := by
  by_cases he : Y=y₀
  · subst Y
    simp only [Delta,T,ite_true,sub_self,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  · have hi : Y∈Ico (0:ℝ) y₀ := ⟨hY.1,lt_of_le_of_ne hY.2 he⟩
    rw [←(stationary_root Y hi).2.2.2]
    exact ⟨(r_pos Y hi).le,(Analysis.r_le_pi Y hi).trans (by linarith [hY.1])⟩

lemma elementary_double_factorial_bound (t t₀ Y Y₀ R R₀ : ℝ)
    (ht : 0≤t) (htt : t≤t₀) (hY : 0≤Y) (hYY : Y≤Y₀)
    (hR : 0≤R) (hRR : R≤R₀) (a b : ℕ) :
    t^(a+b)*Y^a*R^b/(a.factorial*(a+b).factorial*(oddFactorial b:ℝ)) ≤
      (t₀*Y₀)^a/a.factorial*((t₀*R₀)^b/b.factorial) := by
  have ht₀ : 0≤t₀ := ht.trans htt
  have hY₀ : 0≤Y₀ := hY.trans hYY
  have hR₀ : 0≤R₀ := hR.trans hRR
  have hn : 0≤t^(a+b)*Y^a*R^b := by positivity
  have hb : (b.factorial:ℝ)≤((a+b).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show b≤a+b by omega)
  have ho : (1:ℝ)≤oddFactorial b := by exact_mod_cast oddFactorial_pos b
  have hd : (a.factorial:ℝ)*b.factorial≤a.factorial*(a+b).factorial*(oddFactorial b:ℝ) := by
    calc
      _≤(a.factorial:ℝ)*(a+b).factorial := mul_le_mul_of_nonneg_left hb (by positivity)
      _≤_ := le_mul_of_one_le_right (by positivity) ho
  have hnum : t^(a+b)*Y^a*R^b≤(t₀*Y₀)^a*(t₀*R₀)^b := by
    rw [pow_add,mul_pow,mul_pow]
    calc
      _=(t^a*Y^a)*(t^b*R^b) := by ring
      _≤(t₀^a*Y₀^a)*(t₀^b*R₀^b) := by gcongr
      _=_ := by ring
  calc
    _≤(t^(a+b)*Y^a*R^b)/((a.factorial:ℝ)*b.factorial) :=
      div_le_div_of_nonneg_left hn (by positivity) hd
    _≤((t₀*Y₀)^a*(t₀*R₀)^b)/((a.factorial:ℝ)*b.factorial) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _=_ := by ring

lemma polynomial_exponential_weight (q s : ℕ) :
    ((s:ℝ)+1)^q≤((2:ℝ)^q)^s := by
  have hs : (s:ℝ)+1≤(2:ℝ)^s := by
    exact_mod_cast (Nat.succ_le_of_lt (show s<2^s from Nat.lt_two_pow_self))
  calc
    _≤((2:ℝ)^s)^q := pow_le_pow_left₀ (by positivity) hs q
    _=_ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]

lemma factorial_double_majorant (p q : ℕ) (L₀ : ℝ) (hL₀ : 0≤L₀)
    (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) (L : Fin p→ℝ) (hL : ∀ i,L i∈Icc 0 L₀)
    (ab : (Fin p→ℕ)×(Fin p→ℕ)) :
    (((∑ i,ab.2 i:ℕ):ℝ)+1)^q*boundaryDoubleWeight L Y ab ≤
      (∏ i, ((L₀^2/(4*Real.pi^2))*y₀)^(ab.1 i)/(ab.1 i).factorial)*
      (∏ i, (((2:ℝ)^q)*(L₀^2/(4*Real.pi^2))*(Real.pi^2/2))^(ab.2 i)/(ab.2 i).factorial) := by
  classical
  let t₀ : ℝ := L₀^2/(4*Real.pi^2)
  let c : ℝ := (2:ℝ)^q
  let w : Fin p→ℝ := fun i =>
    (L i^2/(4*Real.pi^2))^(ab.1 i+ab.2 i)*Y^(ab.1 i)*(2*Delta Y)^(ab.2 i)/
      ((ab.1 i).factorial*(ab.1 i+ab.2 i).factorial*(oddFactorial (ab.2 i):ℝ))
  have hw (i : Fin p) : 0≤w i := by
    dsimp only [w]
    exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _)
      (pow_nonneg hY.1 _)) (pow_nonneg (closed_root_bounds Y hY).1 _)) (by positivity)
  have hb (i : Fin p) : c^(ab.2 i)*w i≤
      (t₀*y₀)^(ab.1 i)/(ab.1 i).factorial *
      ((c*t₀*(Real.pi^2/2))^(ab.2 i)/(ab.2 i).factorial) := by
    have ht : L i^2/(4*Real.pi^2)≤t₀ := by
      dsimp only [t₀]
      exact div_le_div_of_nonneg_right (sq_le_sq₀ (hL i).1 hL₀ |>.mpr (hL i).2) (by positivity)
    have h := elementary_double_factorial_bound _ t₀ Y y₀ _ (Real.pi^2/2)
      (div_nonneg (sq_nonneg _) (by positivity)) ht hY.1 hY.2
      (closed_root_bounds Y hY).1 (closed_root_bounds Y hY).2 (ab.1 i) (ab.2 i)
    have hm := mul_le_mul_of_nonneg_left h (show 0≤c^(ab.2 i) by positivity)
    dsimp only [w] at *
    convert hm using 1
    rw [mul_pow,mul_pow]
    ring
  change _*(∏ i,w i)≤_
  calc
    _≤c^(∑ i,ab.2 i)*(∏ i,w i) :=
      mul_le_mul_of_nonneg_right (polynomial_exponential_weight q _) (Finset.prod_nonneg (fun i _ => hw i))
    _=∏ i,c^(ab.2 i)*w i := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    _≤∏ i, (t₀*y₀)^(ab.1 i)/(ab.1 i).factorial *
        ((c*t₀*(Real.pi^2/2))^(ab.2 i)/(ab.2 i).factorial) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (hw i)) (fun i _ => hb i)
    _=_ := by rw [Finset.prod_mul_distrib]

theorem boundary_all_moment_majorant_proof (p q : ℕ) (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ, 0<C ∧ ∀ Y∈Icc (0 : ℝ) y₀, ∀ L : Fin p → ℝ,
      (∀ i, L i∈Icc 0 L₀) →
      Summable (fun ab : (Fin p → ℕ) × (Fin p → ℕ) =>
        (((∑ i, ab.2 i : ℕ) : ℝ)+1)^q * boundaryDoubleWeight L Y ab) ∧
      (∑' ab : (Fin p → ℕ) × (Fin p → ℕ),
        (((∑ i, ab.2 i : ℕ) : ℝ)+1)^q * boundaryDoubleWeight L Y ab) ≤ C := by
  let A : ℝ := (L₀^2/(4*Real.pi^2))*y₀
  let B : ℝ := ((2:ℝ)^q)*(L₀^2/(4*Real.pi^2))*(Real.pi^2/2)
  have hA : 0≤A := by dsimp [A];exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) y₀_pos.le
  have hB : 0≤B := by dsimp [B];positivity
  let fa : (Fin p→ℕ)→ℝ := fun a => ∏ i,A^(a i)/(a i).factorial
  let fb : (Fin p→ℕ)→ℝ := fun b => ∏ i,B^(b i)/(b i).factorial
  have ha : Summable fa := summable_fin_tuple_product p (fun _ k => A^k/k.factorial)
    (fun _ => (Analysis.boundary_exp_hasSum A).summable) (by intro i k; positivity)
  have hb : Summable fb := summable_fin_tuple_product p (fun _ k => B^k/k.factorial)
    (fun _ => (Analysis.boundary_exp_hasSum B).summable) (by intro i k; positivity)
  have hna : 0≤fa := by intro a;exact Finset.prod_nonneg (by intro i _;positivity)
  have hnb : 0≤fb := by intro b;exact Finset.prod_nonneg (by intro i _;positivity)
  let F : (Fin p→ℕ)×(Fin p→ℕ)→ℝ := fun ab => fa ab.1*fb ab.2
  have hF : Summable F := ha.mul_of_nonneg hb hna hnb
  have hFn : 0≤F := by intro ab;exact mul_nonneg (hna _) (hnb _)
  have htF : 0≤∑' ab,F ab := tsum_nonneg (fun ab => hFn ab)
  refine ⟨1+∑' ab,F ab,by linarith,?_⟩
  intro Y hY L hL
  have hn (ab : (Fin p→ℕ)×(Fin p→ℕ)) :
      0≤(((∑ i,ab.2 i:ℕ):ℝ)+1)^q*boundaryDoubleWeight L Y ab := by
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro i _
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _)
        (pow_nonneg hY.1 _)) (pow_nonneg (closed_root_bounds Y hY).1 _)
    · positivity
  have hle := factorial_double_majorant p q L₀ hL₀ Y hY L hL
  have hs := hF.of_nonneg_of_le hn hle
  exact ⟨hs,(hs.tsum_le_tsum hle hF).trans (by linarith)⟩

end WP.V5.CoefficientsVolume
