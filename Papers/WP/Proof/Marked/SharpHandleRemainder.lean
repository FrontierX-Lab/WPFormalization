import Papers.WP.Proof.Marked.SharpMergerRemainder
import Papers.WP.Proof.Marked.SharpHandleAlgebra
import Papers.WP.Proof.HigherOrder.V5HandleActualSumAlgebra
import Papers.WP.Proof.Marked.UniformCorrectionBounds

/-! The actual nonseparating row uses the shifted child profile and the
unshifted parent genus factor in the sharp mixed norm. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries Finset WP.Analysis

set_option maxHeartbeats 1400000 in
-- Both actual series factors and the original signed kernel sum are instantiated.
theorem actual_sharp_nonseparating_row (P : PsiTheory) (M : ℝ)
    (hM : 1 ≤ M) (hGap : Real.exp (2/M) < mergerKernelRadius) :
    ∃ G₀ D : ℝ, 0 < G₀ ∧ 0 < D ∧ ∀ g t L : ℕ, 3 ≤ g → 2 ≤ L → ∀ d : List ℕ,
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ (Cq : ℝ), 0 ≤ Cq → ∀ eC eP E eG : ℕ → ℝ,
      (∀ i, 0 ≤ eC i) → (∀ i, 0 ≤ eP i) → (∀ i, 0 ≤ E i) → (∀ i, 0 ≤ eG i) →
      let p := (t::d).length
      let h := (complexity g p:ℝ)
      (L:ℝ) ≤ h →
      (∀ i ≤ L-1, |PowerSeries.coeff i (formalCusp P Y (p+1))| ≤
        eC i*((p:ℝ)+1+M*i)^i) →
      (|cuspCorrection P (g-1) (p+1) Y-
          truncationValue (formalCusp P Y (p+1)) (L-1) (1/(h-1))| ≤
        Cq*((p:ℝ)+1+M*(L-1:ℕ))^(L-1)/(h-1)^(L-1)) →
      (∀ v : List ℕ, v.length=p+1 → ∀ i ≤ L-1,
        |PowerSeries.coeff i (formalProfile P Y v)| ≤ eP i*sharpProfileOrderWeight M i v^i) →
      (∀ v : List ℕ, v.length=p+1 → ∀ i : ℕ, 1 ≤ i → i ≤ L-1 →
        |profile P (g-1) v Y-truncationValue (formalProfile P Y v) i (1/(h-1))| ≤
          E i*sharpProfileOrderWeight M i v^i/(h-1)^i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ L-1 →
        |genusCorrection P g p Y-truncationValue (formalGenus P Y p) i (1/h)| ≤
          eG i*((p:ℝ)+M*i)^i/h^i) →
      |handleOperatorResidual P g t d Y L (1/h)| ≤
        D*(p+M*L)^L*((t::d).sum+M*L)^(2*L-1)/h^L*
          (G₀*(Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
              ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i)+
            ∑ i ∈ range (L-1), sharpLossOneCoefficientBudget
              (sharpCoefficientConvolution eC eP) i * eG (L-1-i)) := by
  obtain ⟨G₀,hG₀,hGenus⟩ := genusCorrection_abs_uniform P
  obtain ⟨K₀,A₀,hρ,hK₀,hA₀,hKern,hA⟩ := selected_actual_kernel_geometric_bounds
  obtain ⟨Cw,hCw,hMoment⟩ := exponential_geometric_moment (by linarith : 0 < mergerKernelRadius)
    hGap hK₀ 1
  let D := 8*Cw*A₀*Real.exp 3
  refine ⟨G₀,D,hG₀,by unfold D; positivity,?_⟩
  intro g t L hg hL d Y hY Cq hCq eC eP E eG heC heP hE heG
  dsimp only
  intro hLh hCuspCoeff hCuspRem hProfileCoeff hProfileRem hGenusRem
  let p := (t::d).length
  let h : ℝ := complexity g p
  let S := sharpProfileOrderWeight M L (t::d)
  let K := (p:ℝ)+M*L
  let X := ((t::d).sum:ℝ)+M*L
  let β := 2/M
  let Q := Cq+(∑ i ∈ range (L-1), eC i*E (L-1-i))+
    ∑ i ∈ range (L-1), sharpCoefficientConvolution eC eP i
  let er (i : ℕ) := sharpLossOneCoefficientBudget (sharpCoefficientConvolution eC eP) i
  let R := G₀*Q+∑ i ∈ range (L-1), er i*eG (L-1-i)
  let F := 2*A₀*Real.exp 3*S^(L-1)/h^L*R
  have hp : 1 ≤ p := by unfold p; simp
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : 0 < h := hL0.trans_le hLh
  have hh2 : 2 ≤ h := (show (2:ℝ) ≤ L by exact_mod_cast hL).trans hLh
  have hp' : p+2-1 = p+1 := by omega
  have hChanged : complexity (g-1) (p+2)=complexity g p := by unfold complexity; omega
  have hChanged' : (complexity (g-1) (p+2):ℝ)=h := by unfold h; rw [hChanged]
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
  have hCh : 0 ≤ h-1 := by linarith
  have hQ : 0 ≤ Q := by
    exact add_nonneg (add_nonneg hCq (sum_nonneg fun i _ => mul_nonneg (heC i) (hE _)))
      (sum_nonneg fun i _ => sharpCoefficientConvolution_nonneg eC eP heC heP i)
  have her (i : ℕ) : 0 ≤ er i := sharpLossOneCoefficientBudget_nonneg _
    (sharpCoefficientConvolution_nonneg eC eP heC heP) i
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hG₀.le hQ)
    (sum_nonneg fun i _ => mul_nonneg (her i) (heG _))
  have hF : 0 ≤ F := by unfold F; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  let F' := F/Real.exp (β*(t::d).sum)
  have hF' : 0 ≤ F' := div_nonneg hF (Real.exp_pos _).le
  have hkernel := hMoment (fun l => (weight Y l:ℂ))
    (fun l => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hKern Y hY l) β le_rfl
  simp only [pow_one,Complex.norm_real,Real.norm_eq_abs] at hkernel
  have hScalar (i : ℕ) (hi : i ≤ L-1) : (p:ℝ)+1+M*i ≤ S := by
    have hiR : (i:ℝ)+1 ≤ L := by exact_mod_cast (show i+1≤L by omega)
    have h := mul_le_mul_of_nonneg_left hiR hMh.le
    have hc : (p:ℝ)+1+M*i ≤ K := by unfold K; nlinarith only [h,hM]
    exact hc.trans hKS
  have hStable : Stable g p := by unfold Stable; omega
  have hGnorm : |genusCorrection P g p Y| ≤ G₀ := hGenus g p hp hStable Y hY
  have hG (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ L-1) :
      |genusCorrection P g p Y-truncationValue (formalGenus P Y p) i (1/h)| ≤ eG i*S^i/h^i := by
    have hR' : (p:ℝ)+M*i ≤ S := (show (p:ℝ)+M*i ≤ (p:ℝ)+1+M*i by linarith).trans
      (hScalar i hi')
    exact (hGenusRem i hi hi').trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR' _) (heG i)) (pow_nonneg hh.le _))
  have hAtom (l u : ℕ) (hu : u < t+l-1) :
      |handleAtomValue P g t d Y l u-truncationValue (handleAtomSeries P Y t d l u) L (1/h)| ≤
        F'*Real.exp (β*((t::d).sum+l)) := by
    have hFactor : F'*Real.exp (β*((t::d).sum+l)) = F*Real.exp (β*l) := by
      unfold F'
      rw [mul_add,Real.exp_add]
      field_simp
    rw [hFactor]
    let v := contractionProfile t d l u
    have hv : v.length=p+1 := by simp only [v,contractionProfile_length_exact,p,List.length_cons]
    have hv' : v.length=p+2-1 := hv.trans hp'.symm
    have hvp : (v.length:ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hv.le
    have hvD : (v.sum:ℝ) ≤ ((t::d).sum:ℝ)+l := by
      exact_mod_cast contractionProfile_sum_weak t l u d hu
    let eβ := Real.exp (β*l)
    have hEdeg : 1 ≤ eβ := Real.one_le_exp (by positivity)
    have heβ : 0 ≤ eβ := (Real.exp_pos _).le
    have hChild (i : ℕ) (hi : i ≤ L-1) : sharpProfileOrderWeight M i v^i ≤ S^i*eβ := by
      have hb := sharp_profile_child_weight p v.length (t::d).sum v.sum l M i L
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hM (by omega) hvp hvD
      simpa only [sharpProfileOrderWeight,mul_pow,pow_mul,S,eβ,β,div_mul_eq_mul_div] using hb
    have hc (i : ℕ) (hi : i ≤ L-1) : |PowerSeries.coeff i (formalCusp P Y (p+1))| ≤ eC i*S^i :=
      (hCuspCoeff i hi).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hScalar i hi) _) (heC i))
    have hc' : |cuspCorrection P (g-1) (p+1) Y-
        truncationValue (formalCusp P Y (p+1)) (L-1) (1/(h-1))| ≤ Cq*S^(L-1)/(h-1)^(L-1) :=
      hCuspRem.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hScalar (L-1) le_rfl) _) hCq) (pow_nonneg hCh _))
    have hvCoeff (i : ℕ) (hi : i ≤ L-1) : |PowerSeries.coeff i (formalProfile P Y v)| ≤
        eP i*S^i*eβ :=
      (hProfileCoeff v hv i hi).trans ((mul_le_mul_of_nonneg_left (hChild i hi) (heP i)).trans_eq
        (by ring))
    have hvRem (i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L-1) :
        |profile P (g-1) v Y-truncationValue (formalProfile P Y v) i (1/(h-1))| ≤
          (E i*eβ)*S^i/(h-1)^i :=
      (hProfileRem v hv i hi hiL).trans (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hChild i hiL) (hE i)).trans_eq (by ring)) (pow_nonneg hCh _))
    have hLh' : (L:ℝ) ≤ (complexity (g-1) (p+2):ℝ) := by rw [hChanged']; exact hLh
    have hRaw := actual_sharp_merger_atom P (g-1) (p+2) L (by omega) (by omega) hL v hv'
      S eβ hSL hLh' hEdeg Y hY Cq hCq eC eP E heC heP hE
      (by simpa only [hp',hChanged'] using hc')
      (by simpa only [hChanged'] using hvRem)
      (by simpa only [hp'] using hc) hvCoeff
    simp only [hp',hChanged'] at hRaw
    let q := formalCusp P Y (p+1)*formalProfile P Y v
    let S₀ := PowerSeries.C (2*A Y)*complexityShift 1 (PowerSeries.X*q)
    let x := 2*(W P (g-1) (p+1) Y/W P (g-1) (p+2) Y)*profile P (g-1) v Y
    have hA' : |A Y| ≤ A₀ := hA Y hY
    have hFactor2 : S₀ = PowerSeries.C 2*(PowerSeries.C (A Y)*complexityShift 1 (PowerSeries.X*q)) := by
      unfold S₀
      rw [map_mul]
      ring
    have hx : |x-truncationValue S₀ L (1/h)| ≤ (2*A₀*Real.exp 3*Q*eβ)*S^(L-1)/h^L := by
      rw [hFactor2,truncationValue_C_mul]
      have he : x-2*truncationValue (PowerSeries.C (A Y)*complexityShift 1 (PowerSeries.X*q)) L (1/h)=
          2*((W P (g-1) (p+1) Y/W P (g-1) (p+2) Y)*profile P (g-1) v Y-
            truncationValue (PowerSeries.C (A Y)*complexityShift 1 (PowerSeries.X*q)) L (1/h)) := by
        unfold x
        ring
      rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hs := mul_le_mul_of_nonneg_left hRaw (by norm_num : (0:ℝ) ≤ 2)
      apply hs.trans
      change 2*(|A Y| * Real.exp 3*S^(L-1)/h^L*Q*eβ) ≤ _
      have hu := mul_le_mul_of_nonneg_right hA' (show
        0 ≤ Real.exp 3*S^(L-1)/h^L*Q*eβ by positivity)
      convert mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring
    have hProd (i : ℕ) (hi : i ≤ L-1) : |PowerSeries.coeff i q| ≤
        (sharpCoefficientConvolution eC eP i*eβ)*S^i :=
      sharp_coefficient_product_bound _ _ i S eβ eC eP hS0 heβ heC heP
        (fun j hj => hc j (hj.trans hi)) (fun j hj => hvCoeff j (hj.trans hi))
    have hFcoef (i : ℕ) (hi : i < L-1) : |PowerSeries.coeff (i+1) S₀| ≤
        (2*A₀*er i*eβ)*S^i := by
      have hSi : (i:ℝ) ≤ S := (by exact_mod_cast (show i≤L by omega) : (i:ℝ) ≤ L).trans hSL
      have he := sharp_loss_one_prefix_coefficient q i S
        (fun j => sharpCoefficientConvolution eC eP j*eβ) hSi
        (fun j => mul_nonneg (sharpCoefficientConvolution_nonneg eC eP heC heP j) heβ)
        (fun j hj => hProd j (hj.trans hi.le))
      have heq : sharpLossOneCoefficientBudget (fun j => sharpCoefficientConvolution eC eP j*eβ) i =
          er i*eβ := by
        unfold er
        simp only [sharpLossOneCoefficientBudget]
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      rw [heq] at he
      unfold S₀
      rw [PowerSeries.coeff_C_mul,abs_mul]
      have hA2 : |2*A Y| ≤ 2*A₀ := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hA' (by norm_num)
      exact (mul_le_mul hA2 he (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hF0 : PowerSeries.coeff 0 S₀=0 := by
      simp only [S₀,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,PowerSeries.constantCoeff_C,
        complexityShift_constant,PowerSeries.constantCoeff_X,zero_mul,mul_zero]
    have hFinal := sharp_zero_constant_product_remainder x (genusCorrection P g p Y) S₀
      (formalGenus P Y p) L hL S h (2*A₀*Real.exp 3*Q*eβ) G₀
      (fun i => 2*A₀*er i*eβ) eG hS0 hh (by positivity) hG₀.le
      (fun i => by have := her i; positivity) heG hF0 hGnorm hx hFcoef hG
    have hActual : handleAtomValue P g t d Y l u=x*genusCorrection P g p Y := by
      have hWc : W P (g-1) (p+2) Y ≠ 0 :=
        (W_pos P (g-1) (p+2) (by omega) (by unfold Stable; omega) Y hY).ne'
      have hWp : W P g p Y ≠ 0 := (W_pos P g p hp hStable Y hY).ne'
      rw [genusCorrection_of_pos P g p Y (by omega)]
      unfold handleAtomValue x v
      simp only [p,List.length_cons] at hWc hWp ⊢
      rw [show (d.length+1)+1=d.length+2 by omega]
      field_simp [hWc,hWp]
    have hFormal : handleAtomSeries P Y t d l u=S₀*formalGenus P Y p := by
      unfold handleAtomSeries S₀ q v
      simp only [p,List.length_cons]
    rw [hActual,hFormal]
    apply hFinal.trans
    let R' := ∑ i ∈ range (L-1), er i*eG (L-1-i)
    have hR' : 0 ≤ R' := sum_nonneg fun i _ => mul_nonneg (her i) (heG _)
    have hExp : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have hFact : G₀*(2*A₀*Real.exp 3*Q*eβ) +
        ∑ i ∈ range (L-1), (2*A₀*er i*eβ)*eG (L-1-i) ≤ 2*A₀*Real.exp 3*R*eβ := by
      have hEq : (∑ i ∈ range (L-1), (2*A₀*er i*eβ)*eG (L-1-i)) = 2*A₀*R'*eβ := by
        unfold R'
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      rw [hEq]
      have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hR' hExp)
        (show 0 ≤ 2*A₀*eβ by positivity)
      change _ ≤ 2*A₀*Real.exp 3*(G₀*Q+R')*eβ
      nlinarith only [h]
    exact (mul_le_mul_of_nonneg_left hFact (by positivity : 0 ≤ S^(L-1)/h^L)).trans_eq
      (by unfold F eβ; ring)
  have hBound := actual_handle_kernel_node_residual_bound P g t L d (by omega) Y (1/h) β F' Cw
    hY hF' hCw.le hkernel.1 hkernel.2 hAtom
  have hCore : Cw*F'*(2*((t::d).sum:ℝ)+(t::d).length+1)*Real.exp (β*(t::d).sum) =
      Cw*F*(2*((t::d).sum:ℝ)+(t::d).length+1) := by unfold F'; field_simp
  rw [hCore] at hBound
  apply hBound.trans
  have hc := sharp_profile_neighbor_count p (t::d).sum 0 M L (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) le_rfl hM (by omega)
  have hc' : (2*((t::d).sum:ℝ)+p+1)*S^(L-1) ≤ 4*K^L*X^(2*L-1) := by
    rw [hS,mul_pow,← pow_mul]
    simpa only [mul_zero,add_zero,zero_add,mul_assoc,K,X] using hc
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (show
    0 ≤ 2*Cw*A₀*Real.exp 3 by positivity)) (show 0 ≤ R/h^L by positivity)
  convert hf using 1 <;> dsimp only [D,F,K,X,p,h,R,Q,er] <;> ring

end WP.HigherOrder.V5
