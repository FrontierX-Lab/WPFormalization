import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarMoment

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.External WP.RandomGeometry

/-- The original planar small-r integral, uniformly over the ENTIRE rank
range and all original cusp allocations. The central coefficient, analytic
radius, exponential moment and r! cancellation are supplied internally. -/
theorem planar_integral_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ C B u₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∃ g₀ n₀ : ℕ, 4 ≤ g₀ ∧ 2 ≤ n₀ ∧ ∀ g n : ℕ,
      g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ r : ℕ, 2 ≤ r → 2*r ≤ g → ∀ u ∈ Icc (0:ℝ) u₀,
      planarIntegralBound P g n r u ≤
        C*(B*u^2)^r/((n:ℝ)+(r:ℝ))^(r-2) := by
  obtain ⟨b,hb,hbc,g₀,n₀,hg₀,hn₀,hAlloc⟩ := planar_allocation_saddle_uniform P M hM
  let b₁ : ℝ := (b+xCritical)/2
  have hbb : b < b₁ := by dsimp [b₁];linarith
  have hb₁ : b₁ < xCritical := by dsimp [b₁];linarith
  obtain ⟨A,D,hA,hD,hCauchy⟩ := planar_all_derivatives_compact P b₁ (by linarith) hb₁
  let v₀ : ℝ := Real.log (b₁/b)
  have hv₀ : 0 < v₀ := Real.log_pos ((one_lt_div hb).mpr hbb)
  let s : ℝ := v₀/2
  have hs : 0 < s := by dsimp [s];positivity
  let u₀ : ℝ := min 1 (v₀/(4*Real.pi))
  have hu₀ : 0 < u₀ := lt_min (by norm_num) (div_pos hv₀ (by positivity))
  let X : ℝ := max 1 b
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C : ℝ := (3/(2*Real.pi^2))*A
  let B : ℝ := (2*Real.pi/s)^2*D*X*Real.exp v₀
  have hC : 0 < C := by dsimp [C];positivity
  have hB : 0 < B := by dsimp [B];positivity
  refine ⟨C,B,u₀,hC,hB,hu₀,min_le_left _ _,g₀,n₀,hg₀,hn₀,?_⟩
  intro g n hg hn hng r hr hrg u hu
  obtain ⟨hx,hxb,hCoefficient⟩ := hAlloc g n hg hn hng r hr hrg
  let x : ℝ := primitiveSaddleX (g-r+1) (n+2*r-2)
  change x ∈ Ioo (0:ℝ) xCritical at hx
  change x ≤ b at hxb
  have hx0 : 0 ≤ x := hx.1.le
  let v : ℝ := 2*Real.pi*u+s
  have hu0 : 0 ≤ u := hu.1
  have hv0 : 0 ≤ v := by dsimp [v];positivity
  have hv : v ≤ v₀ := by
    have hu' : u ≤ v₀/(4*Real.pi) := hu.2.trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mp hu'
    dsimp [v,s]
    nlinarith
  have hexp : b*Real.exp v₀=b₁ := by
    rw [Real.exp_log (div_pos (hb.trans hbb) hb)]
    field_simp
  have hz : x*Real.exp v ≤ b₁ := by
    calc
      _ ≤ b*Real.exp v₀ := mul_le_mul hxb (Real.exp_le_exp.mpr hv) (Real.exp_pos _).le hb.le
      _ = _ := hexp
  have hz0 : 0 ≤ x*Real.exp v := mul_nonneg hx.1.le (Real.exp_pos _).le
  have hMoment := planar_integral_le_generating P g n r hr x u s hx.1.le hu.1 hs
    (hz.trans_lt hb₁) hCoefficient
  have hFr : markedF P 0 r (x*Real.exp v) ≤ A*D^r*(r.factorial:ℝ) := by
    have hrNorm := hCauchy r ((x*Real.exp v:ℝ):ℂ)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz0] using hz)
    exact (Complex.re_le_norm _).trans hrNorm
  have hScale : 0 ≤ (3/(2*Real.pi^2))*x^(r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
      ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ))*Real.exp (v*(r-2:ℕ)) := by positivity
  have hPowX : x^(r-2) ≤ X^r :=
    (pow_le_pow_left₀ hx.1.le (hxb.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _))
  have hPowExp : Real.exp (v*(r-2:ℕ)) ≤ (Real.exp v₀)^r := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have ht : ((r-2:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 2
    nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ ((r-2:ℕ):ℝ) by positivity)]
  have hPowU : (2*Real.pi*u/s)^(2*r)=((2*Real.pi/s)^2*u^2)^r := by
    rw [pow_mul]
    congr 1
    ring
  have hBase : ((2*Real.pi/s)^2*u^2)^r*D^r*X^r*(Real.exp v₀)^r=(B*u^2)^r := by
    rw [←mul_pow,←mul_pow,←mul_pow]
    congr 1
    dsimp [B]
    ring
  have hDen : 0 < ((n:ℝ)+(r:ℝ))^(r-2) := by
    have hrr : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
    positivity
  have hFactorial : (r.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ _ := hMoment
    _ ≤ ((3/(2*Real.pi^2))*x^(r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
        ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ))*Real.exp (v*(r-2:ℕ))) *
          (A*D^r*(r.factorial:ℝ)) := mul_le_mul_of_nonneg_left hFr hScale
    _ = C*(((2*Real.pi/s)^2*u^2)^r*D^r*x^(r-2)*Real.exp (v*(r-2:ℕ))) /
        ((n:ℝ)+(r:ℝ))^(r-2) := by
      rw [hPowU]
      dsimp [C]
      field_simp
    _ ≤ C*(((2*Real.pi/s)^2*u^2)^r*D^r*X^r*(Real.exp v₀)^r) /
        ((n:ℝ)+(r:ℝ))^(r-2) := by
      apply div_le_div_of_nonneg_right _ hDen.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPowX (by positivity)) hPowExp
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [hBase]

end WP.V5.CompetingCuts
