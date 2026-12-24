import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.Analysis.GevreyOneInverse

/-! Actual cusp inversion on a linear order window. The only remainder input
is the original C2 scalar estimate; no marked-log or marked-F estimate is an
input. The needed formal coefficient bound is supplied by the proved C1. -/
noncomputable section
open Set PowerSeries
namespace WP.HigherOrder.V5
lemma canonical_cusp_coefficients_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n Y, Y ∈ Icc (0:ℝ) y₀ →
      |cuspCoefficient P Y p n| ≤ C*B^n*(n.factorial:ℝ) := by
  obtain ⟨Ω,R,ρ,hΩ,hconv,hcover,hρ,hR,hphysical,hhol,hweights⟩ := common_complex_gevrey_one_coefficients P
  let σ : ℝ := Real.log ρ/2
  have hσ : 0 < σ := half_pos (Real.log_pos hρ)
  have hgap : σ < Real.log ρ := half_lt_self (Real.log_pos hρ)
  obtain ⟨C,B,M,hC,hB,hM,hprof,hscalar⟩ := hweights σ hσ hgap
  let D : ℝ := B*(((p:ℝ)+M)*Real.exp 1)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C,D,hC,hD,?_⟩
  intro n Y hY
  have he := (le_add_of_nonneg_right (norm_nonneg (ComplexCanonical.genusCoefficient P R (Y:ℂ) p n))).trans
    (hscalar n p hp (Y:ℂ) (hcover Y hY))
  rw [(hphysical Y hY n).2.1 p,Complex.norm_real,Real.norm_eq_abs] at he
  have hw : ((p:ℝ)+M*n)^n ≤ (((p:ℝ)+M)*Real.exp 1)^n*(n.factorial:ℝ) := by
    cases n with
    | zero => simp
    | succ n => exact Analysis.V5.fixed_marking_order_factorial_bound p M (Nat.cast_nonneg _) hM.le _ (by omega)
  apply he.trans
  have ht := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*B^n)
  convert ht using 1
  dsimp [D]
  rw [mul_pow]
  ring

lemma actual_cusp_inverse_gevrey_one_of_scalar (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Cs Bs Ms : ℝ) (hCs : 0 < Cs) (hBs : 0 < Bs) (hMs : 0 ≤ Ms)
    (hscalar : ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → ∀ L : ℕ, 1 ≤ L →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |cuspCorrection P g p Y-∑ j ∈ Finset.range L, cuspCoefficient P Y p j/(complexity g p:ℝ)^j|+
      |genusCorrection P g p Y-∑ j ∈ Finset.range L, genusCoefficient P Y p j/(complexity g p:ℝ)^j| ≤
        Cs*Bs^L*((p:ℝ)+Ms*L)^L/(complexity g p:ℝ)^L) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) →
      ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ c*(complexity g p:ℝ) → ∀ Y ∈ Icc (0:ℝ) y₀,
      |(cuspCorrection P g p Y)⁻¹-
        truncationValue ((formalCusp P Y p)⁻¹) N (1/(complexity g p:ℝ))| ≤
          C*B^N*(N.factorial:ℝ)/(complexity g p:ℝ)^N := by
  obtain ⟨Cc,Bc,hCc,hBc,hcoef⟩ := canonical_cusp_coefficients_gevrey_one P p hp
  let D : ℝ := Bs*(((p:ℝ)+Ms)*Real.exp 1)
  let E : ℝ := 8*(Cc+1)*Bc*Real.exp 1
  let c : ℝ := 1/(16*(Cc+1)*Bc)
  let H : ℝ := max 1 (2*Cs*Bs*((p:ℝ)+Ms)+1)
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨4*Cs+4,D+E,c,H,by positivity,by positivity,hc,hH,?_⟩
  intro g hs hhN hg N hN horder Y hY
  let h : ℝ := complexity g p
  have hh : 0 < h := hH.trans_le hg
  have hfirst := (le_add_of_nonneg_right
    (abs_nonneg (genusCorrection P g p Y-∑ j ∈ Finset.range 1, genusCoefficient P Y p j/h^j))).trans
      (hscalar g hs hhN 1 (by omega) Y hY)
  have hx : |cuspCorrection P g p Y-1| ≤ 1/2 := by
    simp only [Finset.sum_range_one,cuspCoefficient_zero,pow_zero,div_one,pow_one,Nat.cast_one,mul_one] at hfirst
    apply hfirst.trans
    apply (div_le_iff₀ hh).mpr
    have he : 2*Cs*Bs*((p:ℝ)+Ms)+1 ≤ h := (le_max_right _ _).trans hg
    linarith
  have hsource := (le_add_of_nonneg_right
    (abs_nonneg (genusCorrection P g p Y-∑ j ∈ Finset.range N, genusCoefficient P Y p j/h^j))).trans
      (hscalar g hs hhN N hN Y hY)
  have hfac := Analysis.V5.fixed_marking_order_factorial_bound p Ms (Nat.cast_nonneg _) hMs N hN
  have herr : |cuspCorrection P g p Y-Analysis.inversePowerTruncation (formalCusp P Y p) (N-1) h| ≤
      Cs*D^N*(N.factorial:ℝ)/h^N := by
    have heq : N-1+1 = N := by omega
    simp only [Analysis.inversePowerTruncation,formalCusp,PowerSeries.coeff_mk,heq]
    apply hsource.trans
    have ht := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ Cs*Bs^N)) (pow_nonneg hh.le N)
    convert ht using 1
    dsimp [D]
    rw [mul_pow]
    ring
  have hprev : N-1+1 = N := by omega
  have hNr : ((N-1:ℕ):ℝ)+1 = (N:ℝ) := by exact_mod_cast hprev
  have hw : 16*(Cc+1)*Bc*(((N-1:ℕ):ℝ)+1) ≤ h := by
    rw [hNr]
    have he := mul_le_mul_of_nonneg_left horder (by positivity : 0 ≤ 16*(Cc+1)*Bc)
    have hec : 16*(Cc+1)*Bc*c = 1 := by dsimp [c]; field_simp
    nlinarith
  have he := Analysis.inverse_value_truncation_error (formalCusp P Y p) Cc Bc hCc.le hBc
    (formalCusp_constant P Y p) (by
      intro n
      simpa only [formalCusp,PowerSeries.coeff_mk] using hcoef n Y hY)
    (N-1) h hh hw (cuspCorrection P g p Y) (Cs*D^N*(N.factorial:ℝ)/h^N) hx herr
  rw [hprev] at he
  have hDB : D ≤ D+E := le_add_of_nonneg_right hE.le
  have hEB : E ≤ D+E := le_add_of_nonneg_left hD.le
  have hmajor : 4*(Cs*D^N*(N.factorial:ℝ)/h^N)+4*E^N*(N.factorial:ℝ)/h^N ≤
      (4*Cs+4)*(D+E)^N*(N.factorial:ℝ)/h^N := by
    calc
      _ ≤ 4*(Cs*(D+E)^N*(N.factorial:ℝ)/h^N)+4*(D+E)^N*(N.factorial:ℝ)/h^N := by gcongr
      _ = _ := by ring
  have htrunc : Analysis.inversePowerTruncation ((formalCusp P Y p)⁻¹) (N-1) h =
      truncationValue ((formalCusp P Y p)⁻¹) N (1/h) := by
    simp only [Analysis.inversePowerTruncation,hprev,truncationValue,div_pow,one_pow,mul_one_div]
  rw [htrunc] at he
  exact he.trans hmajor
end WP.HigherOrder.V5
