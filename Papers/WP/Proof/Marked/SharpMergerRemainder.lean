import Papers.WP.Proof.Marked.SharpProfileChildWeight
import Papers.WP.Proof.Marked.SharpProfileLargeWeight
import Papers.WP.Proof.HigherOrder.V5MergerActualSumAlgebra
import Papers.WP.Proof.HigherOrder.V5MergerGeometricPrefix
import Papers.WP.Proof.HigherOrder.V5ExponentialKernel

/-! The actual merger row at all orders in the sharp marking-degree norm.
The kernel degree shift is summed at a fixed positive exponential rate. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries Finset WP.Analysis

/-- Nonnegative coefficient bounds for the exact product of two prefixes. -/
def sharpCoefficientConvolution (a b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i+1), a j*b (i-j)

theorem sharpCoefficientConvolution_nonneg (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i : ℕ) :
    0 ≤ sharpCoefficientConvolution a b i := sum_nonneg fun j _ => mul_nonneg (ha j) (hb _)

theorem sharp_coefficient_product_bound (f g : Series) (i : ℕ) (S E : ℝ)
    (a b : ℕ → ℝ) (hS : 0 ≤ S) (hE : 0 ≤ E) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ j ≤ i, |PowerSeries.coeff j f| ≤ a j*S^j)
    (hg : ∀ j ≤ i, |PowerSeries.coeff j g| ≤ b j*S^j*E) :
    |PowerSeries.coeff i (f*g)| ≤ (sharpCoefficientConvolution a b i*E)*S^i := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold sharpCoefficientConvolution
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ i := by have := mem_range.mp hj; omega
  rw [abs_mul]
  have hh := mul_le_mul (hf j hj') (hg (i-j) (Nat.sub_le _ _)) (abs_nonneg _)
    (mul_nonneg (ha j) (pow_nonneg hS _))
  apply hh.trans_eq
  have hPow : S^j*S^(i-j)=S^i := by rw [← pow_add,Nat.add_sub_of_le hj']
  calc
    _ = (a j*b (i-j)*E)*(S^j*S^(i-j)) := by ring
    _ = _ := by rw [hPow]

/-- One actual merger atom, with independent coefficient budgets at each
strict lower order. The extra factor can account for a kernel degree shift. -/
theorem actual_sharp_merger_atom (P : PsiTheory) (g p L : ℕ)
    (hg : 2 ≤ g) (hp : 2 ≤ p) (hL : 2 ≤ L) (d : List ℕ) (hd : d.length=p-1)
    (S eβ : ℝ) (hS : (L:ℝ) ≤ S) (hLh : (L:ℝ) ≤ (complexity g p:ℝ)) (hEdeg : 1 ≤ eβ)
    (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) (Cq : ℝ) (hCq : 0 ≤ Cq)
    (eC eP E : ℕ → ℝ) (heC : ∀ i, 0 ≤ eC i) (heP : ∀ i, 0 ≤ eP i) (hE : ∀ i, 0 ≤ E i)
    (hCusp : |cuspCorrection P g (p-1) Y-truncationValue (formalCusp P Y (p-1)) (L-1)
      (1/((complexity g p:ℝ)-1))| ≤ Cq*S^(L-1)/((complexity g p:ℝ)-1)^(L-1))
    (hProfile : ∀ i : ℕ, 1 ≤ i → i ≤ L-1 →
      |profile P g d Y-truncationValue (formalProfile P Y d) i (1/((complexity g p:ℝ)-1))| ≤
        (E i*eβ)*S^i/((complexity g p:ℝ)-1)^i)
    (hCoeffC : ∀ i ≤ L-1, |PowerSeries.coeff i (formalCusp P Y (p-1))| ≤ eC i*S^i)
    (hCoeffP : ∀ i ≤ L-1, |PowerSeries.coeff i (formalProfile P Y d)| ≤ eP i*S^i*eβ) :
    |(W P g (p-1) Y/W P g p Y)*profile P g d Y-
      truncationValue (PowerSeries.C (A Y)*complexityShift 1
        (PowerSeries.X*(formalCusp P Y (p-1)*formalProfile P Y d))) L
        (1/(complexity g p:ℝ))| ≤
      |A Y| * Real.exp 3*S^(L-1)/(complexity g p:ℝ)^L*
        (Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
          ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i)*eβ := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hh : 0 < (complexity g p:ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have heβ : 0 ≤ eβ := zero_le_one.trans hEdeg
  have hκ : (L:ℝ)/(complexity g p:ℝ) ≤ 1 := (div_le_one hh).mpr hLh
  have hProd (i : ℕ) (hi : i < L-1) :
      |PowerSeries.coeff i (formalCusp P Y (p-1)*formalProfile P Y d)| ≤
        (sharpCoefficientConvolution eC eP i*eβ)*S^i :=
    sharp_coefficient_product_bound _ _ i S eβ eC eP hS0 heβ heC heP
      (fun j hj => hCoeffC j (hj.trans hi.le)) (fun j hj => hCoeffP j (hj.trans hi.le))
  have hRaw := actual_merger_atom_single_weight P g p L hg hp hL d hd S 1 hS hκ
    Y hY Cq hCq eC (fun i => sharpCoefficientConvolution eC eP i*eβ) (fun i => E i*eβ)
    heC (fun i => mul_nonneg (sharpCoefficientConvolution_nonneg eC eP heC heP i) heβ)
    (fun i => mul_nonneg (hE i) heβ) hCusp hProfile (fun i hi => hCoeffC i hi.le) hProd
  let R := Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
    ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i
  have hRβ : Cq+(∑ i ∈ range (L-1),eC i*(E (L-1-i)*eβ))+
      ∑ i ∈ range (L-1),sharpCoefficientConvolution eC eP i*eβ ≤ R*eβ := by
    simp_rw [← mul_assoc]
    rw [← sum_mul,← sum_mul]
    have hcq := le_mul_of_one_le_right hCq hEdeg
    unfold R
    nlinarith only [hcq]
  apply hRaw.trans
  change |A Y| * Real.exp (2*1+1)*S^(L-1)/(complexity g p:ℝ)^L*
    (Cq+(∑ i ∈ range (L-1),eC i*(E (L-1-i)*eβ))+
      ∑ i ∈ range (L-1),sharpCoefficientConvolution eC eP i*eβ) ≤
    |A Y| * Real.exp 3*S^(L-1)/(complexity g p:ℝ)^L*R*eβ
  rw [show (2:ℝ)*1+1=3 by norm_num]
  exact (mul_le_mul_of_nonneg_left hRβ (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
-- The original guarded merger atom and the infinite weighted sum are both instantiated.
theorem actual_sharp_merger_row (P : PsiTheory) (M : ℝ)
    (hM : 1 ≤ M) (hGap : Real.exp (2/M) < mergerKernelRadius) :
    ∃ D : ℝ, 0 < D ∧ ∀ g t L : ℕ, 2 ≤ g → 2 ≤ L → ∀ d : List ℕ, 1 ≤ d.length →
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ (Cq : ℝ), 0 ≤ Cq → ∀ eC eP E : ℕ → ℝ,
      (∀ i, 0 ≤ eC i) → (∀ i, 0 ≤ eP i) → (∀ i, 0 ≤ E i) →
      let h := (complexity g (t::d).length:ℝ)
      (L:ℝ) ≤ h →
      (∀ i ≤ L-1, |PowerSeries.coeff i (formalCusp P Y d.length)| ≤
        eC i*((d.length:ℝ)+M*i)^i) →
      |cuspCorrection P g d.length Y-truncationValue (formalCusp P Y d.length) (L-1) (1/(h-1))| ≤
        Cq*((d.length:ℝ)+M*(L-1:ℕ))^(L-1)/(h-1)^(L-1) →
      (∀ v : List ℕ, v.length=d.length → ∀ i ≤ L-1,
        |PowerSeries.coeff i (formalProfile P Y v)| ≤ eP i*sharpProfileOrderWeight M i v^i) →
      (∀ v : List ℕ, v.length=d.length → ∀ i : ℕ, 1 ≤ i → i ≤ L-1 →
        |profile P g v Y-truncationValue (formalProfile P Y v) i (1/(h-1))| ≤
          E i*sharpProfileOrderWeight M i v^i/(h-1)^i) →
      |mergerOperatorResidual P g t d Y L (1/h)| ≤
        D*((t::d).length+M*L)^L*((t::d).sum+M*L)^(2*L-1)/h^L*
          (Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
            ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i) := by
  obtain ⟨K₀,A₀,hρ,hK₀,hA₀,hKern,hA⟩ := selected_actual_kernel_geometric_bounds
  obtain ⟨Cw,hCw,hMoment⟩ := exponential_geometric_moment (by linarith : 0 < mergerKernelRadius)
    hGap hK₀ 0
  let D := 4*Cw*A₀*Real.exp 3
  refine ⟨D,by unfold D; positivity,?_⟩
  intro g t L hg hL d hd Y hY Cq hCq eC eP E heC heP hE
  dsimp only
  intro hLh hCuspCoeff hCuspRem hProfileCoeff hProfileRem
  let p := (t::d).length
  let h : ℝ := complexity g p
  let S := sharpProfileOrderWeight M L (t::d)
  let K := (p:ℝ)+M*L
  let X := ((t::d).sum:ℝ)+M*L
  let β := 2/M
  let R := Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
    ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i
  let F := A₀*Real.exp 3*S^(L-1)/h^L*R
  have hp : 2 ≤ p := by unfold p; simp only [List.length_cons]; omega
  have hpd : p-1=d.length := by unfold p; simp
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : 0 < h := hL0.trans_le hLh
  have hh2 : 2 ≤ h := (show (2:ℝ) ≤ L by exact_mod_cast hL).trans hLh
  have hMh : 0 < M := zero_lt_one.trans_le hM
  have hML : (L:ℝ) ≤ M*L := by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hM hL0.le)
  have hK : (L:ℝ) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hX : (L:ℝ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) (t::d).sum]
  have hX1 : 1 ≤ X := (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)).trans hX
  have hS : S=K*X^2 := rfl
  have hKS : K ≤ S := by rw [hS]; exact le_mul_of_one_le_right (hL0.le.trans hK) (by nlinarith)
  have hSL : (L:ℝ) ≤ S := hK.trans hKS
  have hS0 : 0 ≤ S := hL0.le.trans hSL
  have hChildH : 0 ≤ h-1 := by linarith
  have hR : 0 ≤ R := by
    exact add_nonneg (add_nonneg hCq (sum_nonneg fun i _ => mul_nonneg (heC i) (hE _)))
      (sum_nonneg fun i _ => sharpCoefficientConvolution_nonneg eC eP heC heP i)
  have hF : 0 ≤ F := by unfold F; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  let F' := F/Real.exp (β*(t::d).sum)
  have hF' : 0 ≤ F' := div_nonneg hF (Real.exp_pos _).le
  have hkernel := hMoment (fun l => (weight Y l:ℂ))
    (fun l => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hKern Y hY l) β le_rfl
  simp only [pow_zero,one_mul,Complex.norm_real,Real.norm_eq_abs] at hkernel
  have hScalar (i : ℕ) (hi : i ≤ L-1) : (d.length:ℝ)+M*i ≤ S := by
    have hiR : (i:ℝ) ≤ L := by exact_mod_cast (hi.trans (Nat.sub_le L 1))
    have hpR : (d.length:ℝ) ≤ p := by exact_mod_cast (show d.length ≤ p by omega)
    exact (add_le_add hpR (mul_le_mul_of_nonneg_left hiR hMh.le)).trans hKS
  have hAtom (j : ℕ) (hj : j < d.length) (l : ℕ) :
      |mergerAtomValue P g t d Y j l-truncationValue (mergerAtomSeries P Y t d j l) L (1/h)| ≤
        F'*Real.exp (β*((t::d).sum+l)) := by
    have hFactor : F'*Real.exp (β*((t::d).sum+l)) = F*Real.exp (β*l) := by
      unfold F'
      rw [mul_add,Real.exp_add]
      field_simp
    rw [hFactor]
    unfold mergerAtomValue mergerAtomSeries
    split_ifs with hgGuard
    · let v := mergerProfile t d l j
      have hv : v.length=d.length := mergerProfile_length_exact t l j d hj
      have hvl : v.length=p-1 := hv.trans hpd.symm
      have hvp : (v.length:ℝ) ≤ (p:ℝ)+1 := by
        have hh : v.length ≤ p := by omega
        have hh' : (v.length:ℝ) ≤ p := by exact_mod_cast hh
        linarith
      have hvD : (v.sum:ℝ) ≤ ((t::d).sum:ℝ)+l := by
        exact_mod_cast mergerProfile_sum_weak t l j d hj
      have hChild (i : ℕ) (hi : i ≤ L-1) :
          sharpProfileOrderWeight M i v^i ≤ S^i*Real.exp (β*l) := by
        have hb := sharp_profile_child_weight p v.length (t::d).sum v.sum l M i L
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) hM (by omega) hvp hvD
        simpa only [sharpProfileOrderWeight,mul_pow,pow_mul,S,β,div_mul_eq_mul_div] using hb
      have hc (i : ℕ) (hi : i ≤ L-1) : |PowerSeries.coeff i (formalCusp P Y (p-1))| ≤
          eC i*S^i := by
        rw [hpd]
        exact (hCuspCoeff i hi).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hScalar i hi) _) (heC i))
      have hc' : |cuspCorrection P g (p-1) Y-
          truncationValue (formalCusp P Y (p-1)) (L-1) (1/(h-1))| ≤ Cq*S^(L-1)/(h-1)^(L-1) := by
        rw [hpd]
        exact hCuspRem.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hScalar (L-1) le_rfl) _) hCq) (pow_nonneg hChildH _))
      have hvCoeff (i : ℕ) (hi : i ≤ L-1) : |PowerSeries.coeff i (formalProfile P Y v)| ≤
          eP i*S^i*Real.exp (β*l) :=
        (hProfileCoeff v hv i hi).trans ((mul_le_mul_of_nonneg_left (hChild i hi) (heP i)).trans_eq (by ring))
      have hvRem (i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L-1) :
          |profile P g v Y-truncationValue (formalProfile P Y v) i (1/(h-1))| ≤
            (E i*Real.exp (β*l))*S^i/(h-1)^i :=
        (hProfileRem v hv i hi hiL).trans (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hChild i hiL) (hE i)).trans_eq (by ring))
          (pow_nonneg hChildH _))
      let eβ := Real.exp (β*l)
      have hEdeg : 1 ≤ eβ := Real.one_le_exp (by positivity)
      have heβ : 0 ≤ eβ := (Real.exp_pos _).le
      have hRaw := actual_sharp_merger_atom P g p L hg hp hL v hvl S eβ hSL hLh hEdeg
        Y hY Cq hCq eC eP E heC heP hE hc' hvRem hc hvCoeff
      have hA' : |A Y| ≤ A₀ := hA Y hY
      have he : |(W P g (p-1) Y/W P g p Y)*profile P g v Y-
          truncationValue (PowerSeries.C (A Y)*complexityShift 1
            (PowerSeries.X*(formalCusp P Y (p-1)*formalProfile P Y v))) L (1/h)| ≤
          F*Real.exp (β*l) := by
        apply hRaw.trans
        change |A Y| * Real.exp 3*S^(L-1)/h^L*R*eβ ≤ F*eβ
        have hU : 0 ≤ Real.exp 3*S^(L-1)/h^L*R*eβ := by positivity
        have hv := mul_le_mul_of_nonneg_right hA' hU
        convert hv using 1 <;> (try unfold F) <;> ring
      simpa only [hpd, h, p, v, List.length_cons, Nat.add_sub_cancel] using he
    · simp only [truncationValue,map_zero,zero_mul,sum_const_zero,sub_self,abs_zero]
      exact mul_nonneg hF (Real.exp_pos _).le
  have hBound := actual_merger_kernel_label_residual_bound P g t L d hg Y (1/h) β F' Cw
    hY hF' hCw.le hkernel.1 hkernel.2 hAtom
  have hCore : Cw*F'*(2*((t::d).sum:ℝ)+(t::d).length+1)*Real.exp (β*(t::d).sum) =
      Cw*F*(2*((t::d).sum:ℝ)+(t::d).length+1) := by
    unfold F'
    field_simp
  rw [hCore] at hBound
  apply hBound.trans
  have hc := sharp_profile_neighbor_count p (t::d).sum 0 M L (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) le_rfl hM (by omega)
  have hc' : (2*((t::d).sum:ℝ)+p+1)*S^(L-1) ≤ 4*K^L*X^(2*L-1) := by
    rw [hS,mul_pow,← pow_mul]
    simpa only [mul_zero,add_zero,zero_add,mul_assoc,K,X] using hc
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (show
    0 ≤ Cw*A₀*Real.exp 3 by positivity)) (show 0 ≤ R/h^L by positivity)
  convert hf using 1 <;> dsimp only [D,F,K,X,p,h,R] <;> ring

end WP.HigherOrder.V5
