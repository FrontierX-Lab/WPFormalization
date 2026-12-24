import Papers.WP.Proof.HigherOrder.V5SeparatingActualScalarFactors
import Papers.WP.Proof.HigherOrder.V5ActualRecursiveGevreyOne

/-! The actual scalar core of a low-loss separating component keeps one
marking power per order. No sharp profile error enters this scalar step. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries Finset

set_option maxHeartbeats 1600000 in
-- The actual finite factors are combined without products of unknown errors.
theorem sharp_separating_scalar_core (P : PsiTheory) :
    ∃ M₀ D B : ℝ, 2 ≤ M₀ ∧ 0 < D ∧ 1 ≤ B ∧
      ∀ M ≥ M₀, ∀ g p j s L : ℕ, j ≤ g → s < p → Stable (g-j) (p-s) →
        1 ≤ 2*j+s → 2*j+s < L → ∀ Y ∈ Icc (0:ℝ) y₀,
        let r := 2*j+s
        let q := L-r
        let h := (complexity g p:ℝ)
        let Z := (p:ℝ)+M*L
        2*(r:ℝ) ≤ h → (L:ℝ) ≤ h →
        (∀ i < q, |PowerSeries.coeff i (ratioCoreSeries (formalHierarchyJet P Y) p j s)| ≤
          D^r*B^i*Z^i) ∧
        |actualLargeRatioCore P g p j s Y-
          truncationValue (ratioCoreSeries (formalHierarchyJet P Y) p j s) q (1/h)| ≤
          D^r*B^q*Z^q/h^q := by
  obtain ⟨_Kw,_A₀,hρ,_hKw,_hA₀,_hweight,_hAbs⟩ := selected_actual_kernel_geometric_bounds
  let σ := Real.log mergerKernelRadius/2
  have hσ : 0 < σ := by unfold σ; exact div_pos (Real.log_pos hρ) (by norm_num)
  have hGap : σ < Real.log mergerKernelRadius := by unfold σ at *; linarith
  obtain ⟨Cr,Br,mr,hCr,hBr,_hmr,hPower,hScalar⟩ := actual_recursive_gevrey_one_remainders P σ hσ hGap
  obtain ⟨C,Bc,Mc,hC,hBc,hMc,_hProfile,hCoeff⟩ := selected_actual_coefficients_ge_one P σ hσ hGap
  obtain ⟨V,hV,hFactor⟩ := actual_large_ratio_factors_linear_uniform P
  let M₀ := max 2 (max (mr:ℝ) Mc)
  let Dp := Real.exp 1*(2*C)^3
  let De := (2+4*C)*Real.exp 4
  let Dc := 3*Dp*De*V^2
  let D := max Dp (Dc*(1+Cr))
  let B := 2*max (8*Bc) Br
  have hM₂ : 2 ≤ M₀ := le_max_left _ _
  have hDp : 0 < Dp := by unfold Dp; positivity
  have hDe : 0 < De := by unfold De; positivity
  have hD : 0 < D := hDp.trans_le (le_max_left _ _)
  have hB1 : 1 ≤ B := by unfold B; linarith [le_max_left (8*Bc) Br]
  refine ⟨M₀,D,B,hM₂,hD,hB1,?_⟩
  intro M hM g p j s L hj hp hStable hr1 hrL Y hY
  dsimp only
  intro hrh hLh
  have hM2 : 2 ≤ M := hM₂.trans hM
  have hM0 : 0 ≤ M := by linarith
  have hMr : (mr:ℝ) ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMc' : Mc ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  let r := 2*j+s
  let q := L-r
  let n := r+j
  let h : ℝ := complexity g p
  let Z := (p:ℝ)+M*L
  let f := formalLargeRatioFactor (formalHierarchyJet P Y) p j s
  let x := actualLargeRatioFactor P g p j s Y
  let E (i : ℕ) := Cr*Br^i
  have hE (i : ℕ) : 0 ≤ E i := by unfold E; positivity
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g p by unfold complexity Stable at *; omega)
  have hZ0 : 0 ≤ Z := by unfold Z; positivity
  have hZ : (L:ℝ) ≤ Z := by
    have he := mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg (α := ℝ) L)
    unfold Z
    nlinarith only [he,Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) p]
  have hq : 1 ≤ q := by unfold q r; omega
  have hnr : n ≤ 2*r := by unfold n r; omega
  have hLh' : (L:ℝ)/h ≤ 1 := (div_le_one hh).mpr hLh
  have hscale (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (p i : ℕ) :
      (p:ℝ)+(mr:ℝ)*i ≤ exponentialOrderScale M a p i := by
    have he := (le_div_iff₀ ha).mpr (show (mr:ℝ)*a ≤ M from
      (mul_le_of_le_one_right (Nat.cast_nonneg mr) ha1).trans hMr)
    have hm := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) i)
    unfold exponentialOrderScale
    rw [div_mul_eq_mul_div] at hm
    linarith only [hm]
  have hPrev (i : ℕ) (hi : 1 ≤ i) (hiL : i < L) (st : Fin 4) :
      ExponentialRemainderStage P M 1 σ st i (E i) := by
    have hP : ExponentialProfileRemainderBound P M 1 σ i (E i) := by
      intro a ha ha1 g' d hd hs hh' Y' hY'
      have he := hPower g' d hd hs i hi Y' hY'
      simp only [Nat.cast_add,Nat.cast_mul] at he
      have hGrow := pow_le_pow_left₀ (by positivity) (hscale a ha ha1 d.length i) i
      have hExp : Real.exp (σ*d.sum) ≤ Real.exp ((σ+a)*d.sum) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) d.sum)])
      rw [truncationValue_at_inverse]
      simp only [formalProfile,PowerSeries.coeff_mk]
      exact he.trans (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hGrow (hE i)) (by positivity)) hExp (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (hE i) (pow_nonneg
          (exponentialOrderScale_nonneg hM0 ha _ _) _)) (by positivity)))
    have hsBound (allowed : ℕ → Prop) :
        ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) allowed M 1 i (E i) ∧
        ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) allowed M 1 i (E i) := by
      have hBoth (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (g' p' : ℕ) (hp' : 1 ≤ p')
          (hs : Stable g' p') (Y' : ℝ) (hY' : Y' ∈ Icc (0:ℝ) y₀) :
          |cuspCorrection P g' p' Y'-truncationValue (formalCusp P Y' p') i
              (1/(complexity g' p':ℝ))|+
          |genusCorrection P g' p' Y'-truncationValue (formalGenus P Y' p') i
              (1/(complexity g' p':ℝ))| ≤
            E i*exponentialOrderScale M a p' i^i/(complexity g' p':ℝ)^i := by
        have he := hScalar g' p' hp' hs i hi Y' hY'
        simp only [Nat.cast_add,Nat.cast_mul] at he
        simp only [truncationValue_at_inverse,formalCusp,formalGenus,PowerSeries.coeff_mk]
        exact he.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hscale a ha ha1 p' i) _)
            (hE i)) (by positivity))
      exact ⟨fun a ha ha1 g' p' _ hp' hs _ Y' hY' => (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hBoth a ha ha1 g' p' hp' hs Y' hY'),
        fun a ha ha1 g' p' _ hp' hs _ Y' hY' => (le_add_of_nonneg_left (abs_nonneg _)).trans
          (hBoth a ha ha1 g' p' hp' hs Y' hY')⟩
    fin_cases st
    · exact hP
    · exact (hsBound _).1
    · exact (hsBound _).2
    · exact (hsBound _).2
  have hFactor' (a : ℕ) (ha : a < n) : |x a| ≤ V := hFactor g p j s hj hp hStable Y hY hrh a ha
  have hKnown (p' i : ℕ) (hp' : 1 ≤ p') (hpp : p' ≤ p+r) (hi : i+r ≤ L) :
      |PowerSeries.coeff i (formalCusp P Y p')|+|PowerSeries.coeff i (formalGenus P Y p')| ≤
        C*Bc^i*Z^i := by
    have hh := known_loss_shifted_scale_le M Mc 1 1 p p' r i L hMc.le (by norm_num) le_rfl
      (by linarith) (by simpa only [mul_one] using hMc') hpp (by omega)
    have hw : (p':ℝ)+Mc*i ≤ Z := by simpa only [exponentialOrderScale,Z,div_one] using hh
    simpa only [formalCusp,formalGenus,PowerSeries.coeff_mk] using
      (hCoeff i p' hp' Y hY).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hw _) (by positivity))
  have hPrefix (a i : ℕ) (ha : a ≤ n) (hi : i < q) :
      |PowerSeries.coeff i (∏ k ∈ range a, f k)| ≤ Dp^r*(2*Bc)^i*Z^i := by
    have hb := formal_large_ratio_prefix_geometric (formalHierarchyJet P Y) p j s a i L C Bc Z
      hr1 (by unfold n r at ha; exact ha)
      (by unfold q r at hi; omega) hC hBc hZ
      (by
        intro b hb v hv
        have h := hKnown (p-s+b) v (by omega) (by unfold r at *; omega) (by unfold q r at *; omega)
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans h)
      (by
        intro b hb v hv
        have h := hKnown (p+2*b) v (by omega) (by unfold r at *; omega) (by unfold q r at *; omega)
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans h)
    simpa only [f,Dp,r] using hb
  have hB₁ : 0 ≤ 4*Bc := by positivity
  have hScalarRem := actual_ratio_factor_previous_single_weight P C Bc Mc hC hBc hMc hCoeff
    M 1 σ 1 (by norm_num) (by linarith) (by simpa only [mul_one] using hMc') (by norm_num) le_rfl
    g p j s L hj hp hStable hr1 hrL Y hY hrh hLh' E hE hPrev
  have hErr (a : ℕ) (ha : a<n) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
      |x a-truncationValue (f a) i (1/h)| ≤ De^r*(E i+(4*Bc)^i)*1*Z^i/h^i := by
    simpa only [x,f,De,r,h,Z,exponentialOrderScale,div_one,mul_one] using hScalarRem a ha i hi hi'
  have hCoeff' (a : ℕ) (ha : a<n) (i : ℕ) (hi : i<q) :
      |PowerSeries.coeff i (∏ k ∈ range a, f k)| ≤ Dp^r*(4*Bc)^i*Z^i :=
    (hPrefix a i ha.le hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 2*Bc ≤ 4*Bc) _) (pow_nonneg hDp.le _))
      (pow_nonneg hZ0 _))
  constructor
  · intro i hi
    have hb := hPrefix n i le_rfl hi
    unfold f n r at hb
    rw [formalLargeRatioFactor_product] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ hDp.le (le_max_left _ _) _)
      (pow_le_pow_left₀ (by positivity) (by unfold B; linarith [le_max_left (8*Bc) Br]) _)
      (by positivity) (pow_nonneg hD.le _)) (pow_nonneg hZ0 _))
  · have hb := finite_product_single_weight_geometric_uniform x f n q r hq hnr Z h V Dp De (4*Bc) 1
      hZ0 hh hV hDp.le hDe.le hB₁ (by norm_num) E hE hFactor' hCoeff' hErr
    have hRaw : |(∏ a ∈ range n,x a)-truncationValue (∏ a ∈ range n,f a) q (1/h)| ≤
        Dc^r*Z^q/h^q*((∑ i ∈ range q,(8*Bc)^i*E (q-i))+(8*Bc)^q) := by
      simpa only [Dc,show 2*(4*Bc)=8*Bc by ring,mul_one] using hb
    unfold x f n r at hRaw
    rw [actualLargeRatioFactor_product,formalLargeRatioFactor_product] at hRaw
    apply hRaw.trans
    let B₀ := max (8*Bc) Br
    have hB₀ : 0 ≤ B₀ := (by positivity : 0 ≤ 8*Bc).trans (le_max_left _ _)
    have hsum : (∑ i ∈ range q,(8*Bc)^i*E (q-i)) ≤ Cr*B^q := by
      calc
        _ ≤ ∑ i ∈ range q,Cr*B₀^q := by
          apply sum_le_sum
          intro i hi
          have hi' := (mem_range.mp hi).le
          have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left (8*Bc) Br) i)
            (pow_le_pow_left₀ hBr.le (le_max_right (8*Bc) Br) (q-i))
            (pow_nonneg hBr.le _) (pow_nonneg hB₀ _)
          have he : B₀^i*B₀^(q-i)=B₀^q := by rw [← pow_add,Nat.add_sub_of_le hi']
          calc
            _ = Cr*((8*Bc)^i*Br^(q-i)) := by unfold E; ring
            _ ≤ Cr*(B₀^i*B₀^(q-i)) := mul_le_mul_of_nonneg_left ht hCr.le
            _ = _ := by rw [he]
        _ = (q:ℝ)*(Cr*B₀^q) := by simp
        _ ≤ Cr*B^q := by
          have hn : (q:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast Nat.lt_two_pow_self.le
          rw [show B=2*B₀ by rfl,mul_pow]
          exact (mul_le_mul_of_nonneg_right hn (mul_nonneg hCr.le (pow_nonneg hB₀ _))).trans_eq
            (by ring)
    have hpow : (8*Bc)^q ≤ B^q := pow_le_pow_left₀ (by positivity)
      (by unfold B; linarith [le_max_left (8*Bc) Br]) _
    have hTail : (∑ i ∈ range q,(8*Bc)^i*E (q-i))+(8*Bc)^q ≤ (1+Cr)*B^q := by
      linarith only [hsum,hpow]
    have hCr1 : (1:ℝ) ≤ 1+Cr := by linarith
    have hDpow : Dc^r*(1+Cr) ≤ D^r := by
      have he : 1+Cr ≤ (1+Cr)^r := by
        simpa only [pow_one] using pow_le_pow_right₀ hCr1 (show 1 ≤ r from hr1)
      calc
        _ ≤ Dc^r*(1+Cr)^r := mul_le_mul_of_nonneg_left he (by unfold Dc; positivity)
        _ = (Dc*(1+Cr))^r := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by unfold Dc; positivity) (le_max_right _ _) _
    exact (mul_le_mul_of_nonneg_left hTail (by unfold Dc; positivity)).trans (by
      have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDpow (by positivity : 0 ≤ B^q))
        (by positivity : 0 ≤ Z^q/h^q)
      convert hh' using 1 <;> ring)

end WP.HigherOrder.V5
