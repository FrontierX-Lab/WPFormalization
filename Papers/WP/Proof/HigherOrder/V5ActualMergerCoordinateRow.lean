import Papers.WP.Proof.HigherOrder.V5MergerActualSumAlgebra
import Papers.WP.Proof.HigherOrder.V5ExponentialKernel

/-! The full actual retained merger row, summed over the genuine kernel,
merger labels, and prescribed coordinate path. Its only actual-error input
is the strict previous-order four-stage induction hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_merger_coordinate_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
        ExponentialRemainderStage P M A σ₁ s q (E q)) →
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) < 1 / 2 →
      |mergerCoordinatePathResidual P g d Y L (1 / (complexity g d.length : ℝ))| ≤
        D * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) *
          (E (L - 1) + (∑ i ∈ Finset.range (L - 1), B ^ i * E (L - 1 - i)) + B ^ L) := by
  have hσ₁ : 0 < σ₁ := hσ₀.trans_le hσσ
  have hσgap : σ₀ < Real.log mergerKernelRadius := by linarith
  obtain ⟨C, Bc, Mc, hC, hBc, hMc, hprof, hscalar⟩ := selected_actual_gevrey_coefficients P σ₀ hσ₀ hσgap
  obtain ⟨K, A₀, hρ, hK, hA₀, hweight, hAabs⟩ := selected_actual_kernel_geometric_bounds
  have hρ0 : 0 < mergerKernelRadius := by linarith
  have hexpgap : Real.exp (σ₁ + A) < mergerKernelRadius := by
    calc
      _ < Real.exp (Real.log mergerKernelRadius) := Real.exp_lt_exp.mpr hgap
      _ = _ := Real.exp_log hρ0
  obtain ⟨Cw, hCw, hmoment⟩ := exponential_geometric_moment hρ0 hexpgap hK 0
  have hkernel (Y β : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (hβ : β ≤ σ₁ + A) :
      Summable (fun l : ℕ => |weight Y l| * Real.exp (β * l)) ∧
      (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) ≤ Cw := by
    have hb := hmoment (fun l => (weight Y l : ℂ)) (by
      intro l
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hweight Y hY l) β hβ
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hb
  let B : ℝ := 2 * max (2 * max Bc 1) 1
  let M₀ : ℝ := max 2 (max (2 * A) (Mc * A))
  let D : ℝ := Cw * A₀ * Real.exp 3 * (1 + C + 2 * C ^ 2) * (6 / (Real.exp σ₁ - 1))
  have hB : 2 ≤ B := by dsimp [B]; linarith [le_max_right (2 * max Bc 1) 1]
  have hden : 0 < Real.exp σ₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₁)
  refine ⟨D, B, M₀, by dsimp [D]; positivity, hB, le_max_left _ _, ?_⟩
  intro M hM a ha haA L hL E hE hprev g d hd _hs hh Y hY hsmall
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hAM : 2 * A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMcM : Mc * A ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  let p := d.length
  let h : ℝ := complexity g p
  let Z := exponentialOrderScale M a p L
  let β := σ₁ + a * (L - 1 : ℕ) / L
  let Q := E (L - 1) + (∑ i ∈ Finset.range (L - 1), B ^ i * E (L - 1 - i)) + B ^ L
  let T := Real.exp 3 * (1 + C + 2 * C ^ 2) * Z ^ (L - 1) / h ^ L * Q
  let F := A₀ * T
  have hh0 : 0 < h := by dsimp [h, p]; exact_mod_cast (show 0 < complexity g d.length by omega)
  have hZ : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  change Z / h < 1 / 2 at hsmall
  have hg : 2 ≤ g := small_exponential_weight_genus_two g p L M a (1 / 2) hM0 ha hh (by norm_num) hsmall
  have hκ : (L : ℝ) / h ≤ 1 :=
    ((div_le_div_of_nonneg_right hZ hh0.le).trans hsmall.le).trans (by norm_num)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hβlow : σ₁ ≤ β := by
    dsimp [β]
    have hx : 0 ≤ a * (L - 1 : ℕ) / L := by positivity
    linarith
  have hβ0 : 0 ≤ β := hσ₁.le.trans hβlow
  have hβhigh : β ≤ σ₁ + A := by
    have hcast : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le L 1)
    have hx : a * (L - 1 : ℕ) / L ≤ a := (div_le_iff₀ hL0).mpr (mul_le_mul_of_nonneg_left hcast ha.le)
    dsimp [β]
    linarith
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg (add_nonneg (hE _) (Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _)))) (by positivity)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hF : 0 ≤ F := mul_nonneg hA₀.le hT
  obtain ⟨hwmom, hwsum⟩ := hkernel Y β hY hβhigh
  have hrow (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (_ht : t ∈ Finset.range d[i]!) :
      |mergerOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L (1 / h)| ≤
        Cw * F * (2 * ((beforeCoordinate d i t).sum : ℝ) + p + 1) *
          Real.exp (β * (beforeCoordinate d i t).sum) := by
    let v := beforeCoordinate d i t
    let tail := v.eraseIdx i
    have hvlen : v.length = p := beforeCoordinate_length d i t
    have hiV : i < v.length := by rw [hvlen]; exact Finset.mem_range.mp hi
    have hself : v[i]! = t := beforeCoordinate_self d i t (Finset.mem_range.mp hi)
    obtain ⟨hsum, hlen⟩ := sum_eraseIdx_component v i hiV
    have htail : tail.length + 1 = p := hlen.trans hvlen
    have htailP : tail.length = p - 1 := by omega
    have hsumhead : (t :: tail).sum = v.sum := by simpa only [List.sum_cons, hself] using hsum
    have hatom (j : ℕ) (hj : j < tail.length) (l : ℕ) :
        |mergerAtomValue P g t tail Y j l - truncationValue (mergerAtomSeries P Y t tail j l) L (1 / h)| ≤
          F * Real.exp (β * ((t :: tail).sum + l)) := by
      by_cases hguard : 1 ≤ t + tail[j]! + l
      · have hp2 : 2 ≤ p := by omega
        have hchild : (mergerProfile t tail l j).length = p - 1 :=
          (mergerProfile_length_exact t l j tail hj).trans htailP
        have hb := actual_merger_atom_from_known_coefficients P C Bc Mc σ₀ hC hBc hMc hσ₀ hprof hscalar
          M A σ₁ a hA hAM hMcM hσσ ha haA g p L hg hp2 hL (mergerProfile t tail l j) hchild 1 Y hκ hY E hE hprev
        have hchildsum : (mergerProfile t tail l j).sum ≤ (t :: tail).sum + l := mergerProfile_sum_weak t l j tail hj
        have he : Real.exp (β * (mergerProfile t tail l j).sum) ≤
            Real.exp (β * ((t :: tail).sum + l)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hchildsum) hβ0)
        have hbase : |WP.A Y| * T ≤ F := mul_le_mul_of_nonneg_right (hAabs Y hY) hT
        have hb' :
            |mergerAtomValue P g t tail Y j l - truncationValue (mergerAtomSeries P Y t tail j l) L (1 / h)| ≤
              (|WP.A Y| * T) * Real.exp (β * (mergerProfile t tail l j).sum) := by
          convert hb using 1
          · simp only [mergerAtomValue, mergerAtomSeries, ite_eq_left hguard, htailP,
              Nat.sub_add_cancel (show 1 ≤ p by omega), h]
          · dsimp only [T, Z, h, β, Q, B]
            norm_num only
            ring
        exact hb'.trans (mul_le_mul hbase he (Real.exp_pos _).le hF)
      · simp only [mergerAtomValue, mergerAtomSeries, ite_eq_right hguard, truncationValue,
          map_zero, zero_mul, Finset.sum_const_zero, sub_self, abs_zero]
        exact mul_nonneg hF (Real.exp_pos _).le
    have hb := actual_merger_kernel_label_residual_bound P g t L tail hg Y (1 / h) β F Cw hY hF hCw.le hwmom hwsum hatom
    simpa only [List.length_cons, htail, hsumhead, v, tail] using hb
  rw [mergerCoordinatePathResidual]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        |mergerOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L (1 / h)| :=
      Finset.sum_le_sum (fun i hi => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        Cw * F * (2 * ((beforeCoordinate d i t).sum : ℝ) + p + 1) * Real.exp (β * (beforeCoordinate d i t).sum) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun t ht => hrow i hi t ht))
    _ = (Cw * F) * (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        (2 * ((beforeCoordinate d i t).sum : ℝ) + p + 1) * Real.exp (β * (beforeCoordinate d i t).sum)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ (Cw * F) * ((6 / (Real.exp σ₁ - 1)) * Z * Real.exp ((σ₁ + a) * d.sum)) :=
      mul_le_mul_of_nonneg_left (merger_prescribed_path_exponential_sum M a σ₁ p L d rfl hM2 ha hσ₁ hd hL) (mul_nonneg hCw.le hF)
    _ = D * Z ^ L / h ^ L * Real.exp ((σ₁ + a) * d.sum) * Q := by
      have hpow : Z ^ (L - 1) * Z = Z ^ L := by rw [← pow_succ]; congr 1; omega
      calc
        _ = D * (Z ^ (L - 1) * Z) / h ^ L * Real.exp ((σ₁ + a) * d.sum) * Q := by dsimp [D, F, T]; ring
        _ = _ := by rw [hpow]

#print axioms actual_merger_coordinate_exponential_row
end WP.HigherOrder.V5
