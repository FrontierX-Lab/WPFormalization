import Papers.WP.Proof.Marked.CuspPolynomialGenusIdentity
import Papers.WP.Proof.HigherOrder.ScalarScaledRemainders
import Papers.WP.Proof.HigherOrder.V5ActualMarkedScalarInputs
import Papers.WP.Proof.HigherOrder.AsymptoticUniqueness
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryShiftRemainder

/-! Formal descent at positive marking counts follows from the actual scalar
quotients and uniqueness of their genuine expansions. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set Finset Filter PowerSeries WP.V5.Spectral.LeadingPantsVolumeProof

set_option maxHeartbeats 1200000 in
theorem formal_genus_descent_all (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (p : ℕ) :
    formalGenus P Y p = descendGenus (formalCusp P Y) (formalGenus P Y (p+1)) p := by
  by_cases hp : 1 ≤ p
  · obtain ⟨C,B,M,hC,hB,hM,hActual⟩ := actual_all_scalar_remainders_single_weight P
    let e (p j : ℕ) := C*B^j*((p:ℝ)+M*j)^j
    have he (p j : ℕ) : 0 ≤ e p j := by unfold e; positivity
    let h (g : ℕ) : ℝ := complexity g p
    have hScale : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop p
    let F := formalGenus P Y p
    let V := formalCusp P Y p
    let G := formalGenus P Y (p+1)
    let W := formalCusp P Y (p+2)
    let T := complexityShift (-1) G
    let u (g : ℕ) := genusCorrection P g p Y
    let v (g : ℕ) := cuspCorrection P g p Y
    let x (g : ℕ) := genusCorrection P g (p+1) Y
    let y (g : ℕ) := cuspCorrection P (g-1) (p+2) Y
    have hs (g : ℕ) (hg : 3 ≤ g) :
        2 ≤ h g ∧ (complexity g (p+1):ℝ)=h g+1 ∧
        (complexity (g-1) (p+2):ℝ)=h g := by
      unfold h
      refine ⟨?_,?_,?_⟩
      · exact_mod_cast (show 2 ≤ complexity g p by unfold complexity; omega)
      · exact_mod_cast (show complexity g (p+1)=complexity g p+1 by unfold complexity; omega)
      · exact_mod_cast (show complexity (g-1) (p+2)=complexity g p by unfold complexity; omega)
    have hF (g j : ℕ) (hg : 3 ≤ g) (hj : 1 ≤ j) :
        |u g-truncationValue F j (1/h g)| ≤ e p j/(h g)^j := by
      have hb := (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hActual g p hp (by unfold Stable; omega) j hj Y hY)
      simpa only [u,F,h,e,truncationValue_at_inverse,formalGenus,PowerSeries.coeff_mk] using hb
    have hV (g j : ℕ) (hg : 3 ≤ g) (hj : 1 ≤ j) :
        |v g-truncationValue V j (1/h g)| ≤ e p j/(h g)^j := by
      have hb := (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hActual g p hp (by unfold Stable; omega) j hj Y hY)
      simpa only [v,V,h,e,truncationValue_at_inverse,formalCusp,PowerSeries.coeff_mk] using hb
    have hW (g j : ℕ) (hg : 3 ≤ g) (hj : 1 ≤ j) :
        |y g-truncationValue W j (1/h g)| ≤ e (p+2) j/(h g)^j := by
      have hb := (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hActual (g-1) (p+2) (by omega) (by unfold Stable; omega) j hj Y hY)
      simpa only [y,W,e,(hs g hg).2.2,truncationValue_at_inverse,formalCusp,
        PowerSeries.coeff_mk] using hb
    let E (j : ℕ) := ∑ k ∈ range j, |PowerSeries.coeff k G|
    have hE (j : ℕ) : 0 ≤ E j := sum_nonneg fun _ _ => abs_nonneg _
    let eT (j : ℕ) := e (p+1) j+E j*8^j
    have heT (j : ℕ) : 0 ≤ eT j := by
      unfold eT
      exact add_nonneg (he _ _) (mul_nonneg (hE j) (by positivity))
    have hT (g j : ℕ) (hg : 3 ≤ g) (hj : 1 ≤ j) :
        |x g-truncationValue T j (1/h g)| ≤ eT j/(h g)^j := by
      have hh : 0 < h g := zero_lt_two.trans_le (hs g hg).1
      have hfirst : |x g-truncationValue G j (1/(h g+1))| ≤ e (p+1) j/(h g+1)^j := by
        have hb := (le_add_of_nonneg_left (abs_nonneg _)).trans
          (hActual g (p+1) (by omega) (by unfold Stable; omega) j hj Y hY)
        simpa only [x,G,e,(hs g hg).2.1,truncationValue_at_inverse,formalGenus,
          PowerSeries.coeff_mk] using hb
      have hsecond := inverse_scale_shift_error G (h g) (-1) 1 (E j) hh
        (by norm_num) (by simpa using (hs g hg).1) (hE j) j hj (fun k hk => by
          simp only [one_pow,mul_one]
          change |PowerSeries.coeff k G| ≤ ∑ l ∈ range j, |PowerSeries.coeff l G|
          exact single_le_sum (f := fun l => |PowerSeries.coeff l G|)
            (fun l _ => abs_nonneg _) (mem_range.mpr hk))
      simp only [sub_neg_eq_add,mul_one] at hsecond
      have ht := (abs_sub_le _ _ _).trans (add_le_add
        (hfirst.trans (div_le_div_of_nonneg_left (he _ _) (pow_pos hh _)
          (pow_le_pow_left₀ hh.le (by linarith) _))) hsecond)
      exact ht.trans_eq (by unfold eT; rw [div_pow]; ring)
    have hVBound (g : ℕ) (hg : 3 ≤ g) : |v g| ≤ 1+e p 1 := by
      have ht := hV g 1 hg le_rfl
      simp only [V,truncationValue_at_inverse,sum_range_succ,sum_range_zero,zero_add,pow_zero,
        div_one,PowerSeries.coeff_zero_eq_constantCoeff,formalCusp_constant,pow_one] at ht
      have hAbs : |v g| ≤ 1+e p 1/h g := by
        apply abs_le.mpr
        constructor
        · linarith only [(abs_le.mp ht).1]
        · linarith only [(abs_le.mp ht).2]
      exact hAbs.trans (add_le_add le_rfl (div_le_self (he _ _) (by linarith [(hs g hg).1])))
    have hWBound (g : ℕ) (hg : 3 ≤ g) : |y g| ≤ 1+e (p+2) 1 := by
      have ht := hW g 1 hg le_rfl
      simp only [W,truncationValue_at_inverse,sum_range_succ,sum_range_zero,zero_add,pow_zero,
        div_one,PowerSeries.coeff_zero_eq_constantCoeff,formalCusp_constant,pow_one] at ht
      have hAbs : |y g| ≤ 1+e (p+2) 1/h g := by
        apply abs_le.mpr
        constructor
        · linarith only [(abs_le.mp ht).1]
        · linarith only [(abs_le.mp ht).2]
      exact hAbs.trans (add_le_add le_rfl (div_le_self (he _ _) (by linarith [(hs g hg).1])))
    let f (g : ℕ) := u g*v g
    have expansion_pair (a b : ℕ → ℝ) (S U : Series)
        (e₁ e₂ : ℕ → ℝ) (he₁ : ∀ j, 0 ≤ e₁ j) (he₂ : ∀ j, 0 ≤ e₂ j)
        (X : ℝ) (hX : 0 ≤ X)
        (hb : ∀ g, 3 ≤ g → |b g| ≤ X)
        (hS : ∀ g j, 3 ≤ g → 1 ≤ j →
          |a g-truncationValue S j (1/h g)| ≤ e₁ j/(h g)^j)
        (hU : ∀ g j, 3 ≤ g → 1 ≤ j →
          |b g-truncationValue U j (1/h g)| ≤ e₂ j/(h g)^j)
        (hSame : ∀ g, 3 ≤ g → f g = a g*b g) :
        HasInversePowerExpansion f h (fun j => PowerSeries.coeff j (S*U)) := by
      intro j
      let L := j+1
      let c (k : ℕ) := |PowerSeries.coeff k S|
      let bound := e₁ L*X+∑ k ∈ range L,c k*e₂ (L-k)
      have hb0 : 0 ≤ bound := add_nonneg (mul_nonneg (he₁ _) hX)
        (sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (he₂ _))
      refine ⟨bound+1,by linarith,3,?_⟩
      intro g hg
      have hh : 0 < h g := zero_lt_two.trans_le (hs g hg).1
      refine ⟨hh,?_⟩
      have ht := product_remainder_scaled_bound_uniform (a g) (b g) S U L (by unfold L; omega)
        1 (h g) X (e₁ L) c e₂ zero_le_one hh hX (he₁ _) (fun _ => abs_nonneg _) he₂
        (hb g hg) (by simpa only [one_pow,mul_one] using hS g L hg (by unfold L; omega))
        (fun i _ => by simp only [c,one_pow,mul_one]; exact le_rfl)
        (fun k hk _ => by simpa only [one_pow,mul_one] using hU g k hg hk)
      simp only [one_pow] at ht
      have hSmall : |a g*b g-truncationValue (S*U) L (1/h g)| ≤ bound/(h g)^L :=
        ht.trans_eq (by unfold bound; ring)
      rw [hSame g hg,← truncationValue_at_inverse]
      exact hSmall.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    have hLeft := expansion_pair u v F V (e p) (e p) (he p) (he p) (1+e p 1)
      (by positivity) hVBound hF hV (fun _ _ => rfl)
    have hRight := expansion_pair x y T W eT (e (p+2)) heT (he (p+2)) (1+e (p+2) 1)
      (by positivity) hWBound hT hW (fun g hg => actual_genus_cusp_cross_identity P g p (by omega) hp Y hY)
    have hCoeff := inverse_power_expansion_unique f h _ _ hScale hLeft hRight
    have hCross : F*V = T*W := PowerSeries.ext (congrFun hCoeff)
    change F = T*W*V⁻¹
    rw [← hCross,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [V]),mul_one]
  · exact formalGenus_descent P Y p (by omega)

end WP.HigherOrder.V5
