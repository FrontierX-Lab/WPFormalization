import Papers.WP.Proof.Marked.SharpProfileInduction
import Papers.WP.Proof.Marked.SharpProfileCoefficientFromRemainder
import Papers.WP.Proof.Marked.SharpProfileScalarInputs
import Papers.WP.Proof.Marked.SharpProfileThreeSourcePath
import Papers.WP.Proof.Marked.SharpProfileBudget
import Papers.WP.Proof.Marked.SharpHandleRemainder
import Papers.WP.Proof.Marked.SharpSeparatingRetainedRow
import Papers.WP.Proof.Marked.SharpSeparatingCentral

/-! Sharp mixed marking and degree control at every order of the actual
normalized WP profile. All strict inputs belong to the original recurrence. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set Finset PowerSeries Filter

set_option maxHeartbeats 1400000 in
theorem actual_sharp_profile_all_orders (P : PsiTheory) :
    ∃ M Q : ℝ, 2 ≤ M ∧ 2 ≤ Q ∧ ∀ L : ℕ, 1 ≤ L → ∀ g : ℕ, ∀ d : List ℕ,
      1 ≤ d.length → Stable g d.length → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-truncationValue (formalProfile P Y d) L
        (1/(complexity g d.length:ℝ))| ≤
        (Q*sharpProfileOrderWeight M L d/(complexity g d.length:ℝ))^L := by
  obtain ⟨η,C₁,hη,hC₁,hFirst⟩ := sharp_profile_actual_first_order P
  obtain ⟨Cs,bs,Ms,hCs,hbs,_hMs,hScalar⟩ := sharp_actual_scalar_inputs P
  obtain ⟨Ml,Dl,Bl,hMl,hDl,hBl,hRetained⟩ := actual_sharp_retained_separating_row P
  obtain ⟨Cc,Bc,δ,hCc,hBc,hδ,hδ1,hCentral⟩ := actual_sharp_central_separating_row P
  obtain ⟨_,_,hRadius,_,_,_,_⟩ := selected_actual_kernel_geometric_bounds
  let σ := Real.log mergerKernelRadius/2
  have hσ : 0 < σ := half_pos (Real.log_pos hRadius)
  let M := max Ml (max Ms (2/σ))
  have hMMl : Ml ≤ M := le_max_left _ _
  have hMMs : Ms ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMσ : 2/σ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 2 ≤ M := hMl.trans hMMl
  have hM₁ : 1 ≤ M := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have hGap : Real.exp (2/M) < mergerKernelRadius := by
    have he : 2/M ≤ σ := (div_le_iff₀ (by linarith : 0 < M)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hσ).mp hMσ)
    calc
      _ ≤ Real.exp σ := Real.exp_le_exp.mpr he
      _ < _ := by
        rw [← Real.exp_log (zero_lt_one.trans hRadius)]
        exact Real.exp_lt_exp.mpr (by dsimp only [σ] at *; linarith)
  obtain ⟨Dm,hDm,hMerger⟩ := actual_sharp_merger_row P M hM₁ hGap
  obtain ⟨G₀,Dh,hG₀,hDh,hHandle⟩ := actual_sharp_nonseparating_row P M hM₁ hGap
  obtain ⟨Cl,hCl,hLow⟩ := hRetained M hMMl hGap
  let A := Dm*(5*Cs)+Dh*(G₀*(5*Cs)+8*Cs^2)+Cl*(10*Dl)+Cc*Bc
  have hA : 0 ≤ A := by
    have hs : 0 ≤ Cs := zero_le_one.trans hCs
    unfold A
    positivity
  let Q := 2+C₁+2*bs+2*Bl+2*Dl+Bc+2/η+2/δ+A
  have hQ2 : 2 ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQ : 0 < Q := by linarith
  have hQbs : 2*bs ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQBl : 2*Bl ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQDl : 2*Dl ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQBc : Bc ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQη : 2/Q ≤ η := by
    apply (div_le_iff₀ hQ).mpr
    rw [mul_comm]
    apply (div_le_iff₀ hη).mp
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQδ : 2/Q ≤ δ := by
    apply (div_le_iff₀ hQ).mpr
    rw [mul_comm]
    apply (div_le_iff₀ hδ).mp
    have h₁ : 0 ≤ 2/η := by positivity
    dsimp only [Q]
    linarith
  have hQA : A ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  have hQ₁ : C₁ ≤ Q := by
    have h₁ : 0 ≤ 2/η := by positivity
    have h₂ : 0 ≤ 2/δ := by positivity
    dsimp only [Q]
    linarith
  let e (i : ℕ) := Q^i
  let c (i : ℕ) := Cs*bs^i
  have he (i : ℕ) : 0 ≤ e i := pow_nonneg hQ.le i
  have hc (i : ℕ) : 0 ≤ c i :=
    mul_nonneg (zero_le_one.trans hCs) (pow_nonneg (zero_le_one.trans hbs) i)
  refine ⟨M,Q,hM,hQ2,?_⟩
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL g d hd hs Y hY
    let h : ℝ := complexity g d.length
    let K := (d.length:ℝ)+M*L
    let X := (d.sum:ℝ)+M*L
    let S := sharpProfileOrderWeight M L d
    have hh : 0 < h := by
      dsimp only [h]
      exact_mod_cast (show 0 < complexity g d.length by unfold Stable complexity at *; omega)
    have hK : 0 ≤ K := by unfold K; positivity
    have hML : (2:ℝ)*L ≤ M*L := mul_le_mul_of_nonneg_right hM (by positivity)
    have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hX : 1 ≤ X := by
      unfold X
      linarith only [hML,hLr,Nat.cast_nonneg (α := ℝ) d.sum]
    have hX0 := zero_le_one.trans hX
    have hSK : K ≤ S := by
      change K ≤ K*X^2
      exact le_mul_of_one_le_right hK (by nlinarith only [hX,sq_nonneg (X-1)])
    have hPrev (g' : ℕ) (v : List ℕ) (hv : 1 ≤ v.length) (hst : Stable g' v.length)
        (i : ℕ) (hi : 1 ≤ i) (hiL : i < L) :
        |profile P g' v Y-truncationValue (formalProfile P Y v) i
          (1/(complexity g' v.length:ℝ))| ≤
          e i*sharpProfileOrderWeight M i v^i/(complexity g' v.length:ℝ)^i := by
      have ht := ih i hiL hi g' v hv hst Y hY
      simpa only [e,div_pow,mul_pow] using ht
    have hCoeff (v : List ℕ) (hv : 1 ≤ v.length) (i : ℕ) (hi : i < L) :
        |PowerSeries.coeff i (formalProfile P Y v)| ≤ e i*sharpProfileOrderWeight M i v^i := by
      by_cases hi0 : i = 0
      · simp [hi0,e,formalProfile,profileCoefficient_zero]
      · simp only [formalProfile,PowerSeries.coeff_mk]
        apply profile_coefficient_bound_of_eventual_remainder P v hv Y hY
        filter_upwards [eventually_ge_atTop (2:ℕ)] with g' hg'
        exact hPrev g' v hv (by unfold Stable; omega) i (by omega) hi
    by_cases hLarge : 2 ≤ Q*S/h
    · have ht := actual_sharp_profile_large_weight_geometric P M 1 Q hM₀ le_rfl hQ.le
        g L d hd hs Y hY (fun i hi => by simpa only [one_mul,mul_pow,e] using hCoeff d hd i hi) hLarge
      simpa only [one_mul] using ht
    have hSmall : Q*S/h < 2 := lt_of_not_ge hLarge
    have hhQ : S/h < 2/Q := by
      rw [lt_div_iff₀ hQ]
      convert hSmall using 1 <;> ring
    have hWin : S/h < δ := hhQ.trans_le hQδ
    have hS : S < h := (div_lt_one hh).mp (hWin.trans_le hδ1)
    have hph : (d.length:ℝ) ≤ S := by unfold K at hSK; linarith only [hSK,hML,hLr]
    by_cases hL1 : L = 1
    · subst L
      have hMark : (d.length:ℝ) ≤ η*h :=
        (div_le_iff₀ hh).mp ((div_le_div_of_nonneg_right hph hh.le).trans (hhQ.trans_le hQη).le)
      have he₁ := hFirst M hM₁ g d hd hs hMark Y hY
      simpa only [pow_one] using he₁.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ₁ (hK.trans hSK)) hh.le)
    have hL₂ : 2 ≤ L := by omega
    have hgh : L+1 < g := by
      have hh' : ((d.length+2*L:ℕ):ℝ) < h := by
        dsimp only [K] at hSK
        push_cast
        linarith only [hSK,hS,hML]
      have ht : d.length+2*L < complexity g d.length := by
        dsimp only [h] at hh'
        exact_mod_cast hh'
      unfold complexity at ht
      omega
    have hg : 3 ≤ g := by omega
    have hLh : (L:ℝ) ≤ h := by dsimp only [K] at hSK; linarith only
      [hSK,hS,hML,hLr,Nat.cast_nonneg (α := ℝ) d.length]
    have hdeg : d.sum ≤ dimension g d.length := by
      have hXK : X ≤ S := by
        have hK1 : 1 ≤ K := by unfold K; linarith only [hML,hLr,Nat.cast_nonneg (α := ℝ) d.length]
        have hsq : X ≤ X^2 := by nlinarith only [hX,sq_nonneg (X-1)]
        exact hsq.trans (by
          change X^2 ≤ K*X^2
          exact le_mul_of_one_le_left (sq_nonneg X) hK1)
      have hD : (d.sum:ℝ) < h := by unfold X at hXK; linarith only [hXK,hS,hML,hLr]
      have hDn : d.sum < complexity g d.length := by
        dsimp only [h] at hD
        exact_mod_cast hD
      unfold dimension complexity at *
      omega
    have hSum := sharp_profile_three_source_path P g L d (by omega) hL hd hs hdeg Y hY
      M (A*Q^(L-1)) hM₁ (by positivity)
    refine (hSum ?_).trans ?_
    · intro t v hp hds
      let p := (t::v).length
      let U := (p+M*L)^L*((t::v).sum+M*L)^(2*L-1)/h^L
      have hU : 0 ≤ U := by unfold U; positivity
      have hp₁ : 1 ≤ p := by simpa only [p,hp] using hd
      have hst : Stable g p := by simpa only [p,hp] using hs
      have hH : (complexity g p:ℝ) = h := by simp only [p,hp,h]
      have hCoeffC (g' p' : ℕ) (hp' : 1 ≤ p') (hst' : Stable g' p') (i : ℕ) :
          |PowerSeries.coeff i (formalCusp P Y p')| ≤ c i*((p':ℝ)+M*i)^i :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans ((hScalar M hMMs g' p' hp' hst' Y hY).1 i)
      have hRemC (g' p' : ℕ) (hp' : 1 ≤ p') (hst' : Stable g' p') (i : ℕ) (hi : 1 ≤ i) :
          |cuspCorrection P g' p' Y-truncationValue (formalCusp P Y p') i
            (1/(complexity g' p':ℝ))| ≤
            c i*((p':ℝ)+M*i)^i/(complexity g' p':ℝ)^i :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans ((hScalar M hMMs g' p' hp' hst' Y hY).2 i hi)
      have hRemG (i : ℕ) (hi : 1 ≤ i) :
          |genusCorrection P g p Y-truncationValue (formalGenus P Y p) i (1/h)| ≤
            c i*((p:ℝ)+M*i)^i/h^i := by
        rw [← hH]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((hScalar M hMMs g p hp₁ hst Y hY).2 i hi)
      let R := c (L-1)+(∑ i ∈ range (L-1), c i*e (L-1-i))+
        ∑ i ∈ range (L-1), sharpCoefficientConvolution c e i
      have hR : R ≤ 5*Cs*Q^(L-1) :=
        sharp_profile_index_budget Cs bs Q (zero_le_one.trans hCs) (zero_le_one.trans hbs) hQ2 hQbs _
      have hBMerger : |mergerOperatorResidual P g t v Y L (1/h)| ≤
          Dm*(5*Cs)*Q^(L-1)*U := by
        by_cases hv : 1 ≤ v.length
        · have hs' : Stable g v.length := by unfold Stable; omega
          have hh' : (complexity g v.length:ℝ) = h-1 := by
            rw [← hH,eq_sub_iff_add_eq]
            exact_mod_cast (show complexity g v.length+1=complexity g p by
              unfold p complexity; simp only [List.length_cons]; omega)
          have hw := hMerger g t L (by omega) hL₂ v hv Y hY (c (L-1)) (hc _) c e e hc he he
          dsimp only at hw
          rw [hH] at hw
          specialize hw hLh (fun i _ => hCoeffC g v.length hv hs' i)
            (by simpa only [hh'] using hRemC g v.length hv hs' (L-1) (by omega))
            (fun w hw i hi => hCoeff w (by omega) i (by omega))
            (fun w hw i hi hi' => by
              simpa only [hw,hh'] using hPrev g w (by omega) (by rwa [hw]) i hi (by omega))
          apply hw.trans
          have hx := mul_le_mul_of_nonneg_left hR (mul_nonneg hDm.le hU)
          convert hx using 1 <;> (try dsimp only [U,R,p]) <;> ring
        · have hnil : v = [] := List.length_eq_zero_iff.mp (by omega)
          subst v
          simp only [mergerOperatorResidual,recursiveMerger,mergerSeries,List.length_nil,Finset.range_zero,
            sum_empty,mul_zero,truncationValue_zero,sub_zero,abs_zero] <;> positivity
      have hHandleStable : Stable (g-1) (p+1) := by unfold Stable; omega
      have hHandleH : (complexity (g-1) (p+1):ℝ) = h-1 := by
        rw [← hH,eq_sub_iff_add_eq]
        exact_mod_cast (show complexity (g-1) (p+1)+1=complexity g p by unfold complexity; omega)
      have hBHandle : |handleOperatorResidual P g t v Y L (1/h)| ≤
          Dh*(G₀*(5*Cs)+8*Cs^2)*Q^(L-1)*U := by
        have hw := hHandle g t L hg hL₂ v Y hY (c (L-1)) (hc _) c e e c hc he he hc
        dsimp only at hw
        rw [hH] at hw
        specialize hw hLh
          (fun i _ => by
            convert hCoeffC (g-1) (p+1) (by omega) hHandleStable i using 1 <;> push_cast <;> rfl)
          (by
            have ht := hRemC (g-1) (p+1) (by omega) hHandleStable (L-1) (by omega)
            rw [hHandleH] at ht
            convert ht using 1 <;> push_cast <;> rfl)
          (fun w hw i hi => hCoeff w (by omega) i (by omega))
          (fun w hw i hi hi' => by
            have ht := hPrev (g-1) w (by omega) (by rwa [hw]) i hi (by omega)
            rw [hw] at ht
            exact (show _ from hHandleH) ▸ ht)
          (fun i hi _ => hRemG i hi)
        apply hw.trans
        have hOther := sharp_profile_loss_one_budget Cs bs Q (zero_le_one.trans hCs)
          (zero_le_one.trans hbs) hQ2 hQbs (L-1)
        have hx := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hR hG₀.le) hOther) (mul_nonneg hDh.le hU)
        convert hx using 1 <;> (try dsimp only [U,R,p,e,c]) <;> ring
      have hBLow : |recursiveSeparatingWeightedLow P g t L v Y-
          truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L-1) t v) L (1/h)| ≤
          Cl*(10*Dl)*Q^(L-1)*U := by
        have hw := hLow g t L hgh hL₂ v Y hY e e he he hCoeff hPrev
        dsimp only at hw
        rw [hH] at hw
        apply hw.trans
        have ht := sharp_retained_profile_budget_geom Dl Bl Q hDl.le (zero_le_one.trans hBl)
          hQ2 hQDl hQBl (L-1)
        rw [Nat.sub_add_cancel hL] at ht
        have hx := mul_le_mul_of_nonneg_left ht (mul_nonneg hCl.le hU)
        convert hx using 1 <;> (try dsimp only [U,p,e]) <;> ring
      have hBCent : |recursiveSeparatingWeightedCentral P g t L v Y| ≤ Cc*Bc*Q^(L-1)*U := by
        have hS' : sharpProfileOrderWeight M L (t::v) ≤ S := by
          change (((t::v).length:ℝ)+M*L)*(((t::v).sum:ℝ)+M*L)^2 ≤ K*X^2
          rw [hp]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (add_le_add (show ((t::v).sum:ℝ) ≤ d.sum by exact_mod_cast hds) le_rfl) 2) hK
        have hwin : sharpProfileOrderWeight M L (t::v)/(complexity g p:ℝ) < δ := by
          rw [hH]
          exact (div_le_div_of_nonneg_right hS' hh.le).trans_lt hWin
        have hw := hCentral M hM g t L v hst hL₂ hwin Y hY
        rw [hH] at hw
        apply hw.trans
        have he₁ : Bc^L ≤ Bc*Q^(L-1) := by
          calc
            _ = Bc^(L-1)*Bc := by rw [← pow_succ,Nat.sub_add_cancel hL]
            _ ≤ Q^(L-1)*Bc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBc.le hQBc _) hBc.le
            _ = _ := by ring
        have hx := mul_le_mul_of_nonneg_right he₁ (mul_nonneg hCc.le hU)
        convert hx using 1 <;> (try dsimp only [U,p]) <;> ring
      change |mergerOperatorResidual P g t v Y L (1/h)| +
        |handleOperatorResidual P g t v Y L (1/h)| +
        |separatingFiniteOperatorResidual P g t v Y L (1/h)| ≤ _
      rw [separating_finite_operator_residual_low_central P g t L v hL₂ hgh Y (1/h) hY]
      have hsSep := (abs_add_le _ _).trans (add_le_add hBLow hBCent)
      have hf := add_le_add (add_le_add hBMerger hBHandle) hsSep
      apply hf.trans_eq
      dsimp only [A,U,p]
      rw [hp]
      ring
    · have hx : A*Q^(L-1) ≤ Q^L := by
        calc
          _ ≤ Q*Q^(L-1) := mul_le_mul_of_nonneg_right hQA (pow_nonneg hQ.le _)
          _ = Q^(L-1)*Q := mul_comm _ _
          _ = Q^L := by rw [← pow_succ,Nat.sub_add_cancel hL]
      have ht := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (pow_nonneg (hK.trans hSK) L)) (pow_nonneg hh.le L)
      simpa only [div_pow,mul_pow] using ht

end WP.HigherOrder.V5
