import Papers.WP.Proof.Marked.SharpProfileLargeWeight
import Papers.WP.Proof.HigherOrder.V5ActualProfilePathIdentity

/-! The actual profile telescopes through all three original finite sources.
A single degree power accounts for the number of genuine path edges. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set Finset PowerSeries

theorem sharp_profile_three_source_path (P : PsiTheory) (g L : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (hL : 1 ≤ L) (hd : 1 ≤ d.length) (hs : Stable g d.length)
    (hdegree : d.sum ≤ dimension g d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (M A : ℝ) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hEdge : ∀ t (v : List ℕ), (t::v).length = d.length → (t::v).sum ≤ d.sum →
      let h := (complexity g d.length:ℝ)
      |mergerOperatorResidual P g t v Y L (1/h)| +
        |handleOperatorResidual P g t v Y L (1/h)| +
        |separatingFiniteOperatorResidual P g t v Y L (1/h)| ≤
          A*(d.length+M*L)^L*((t::v).sum+M*L)^(2*L-1)/h^L) :
    |profile P g d Y-truncationValue (formalProfile P Y d) L (1/(complexity g d.length:ℝ))| ≤
      A*sharpProfileOrderWeight M L d^L/(complexity g d.length:ℝ)^L := by
  let h : ℝ := complexity g d.length
  let K := (d.length:ℝ)+M*L
  let X := (d.sum:ℝ)+M*L
  let R := A*K^L*X^(2*L-1)/h^L
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hR : 0 ≤ R := by unfold R K X; positivity
  have hcount : (∑ i ∈ range d.length,(d[i]!:ℝ)) = (d.sum:ℝ) := by
    rw [sum_range_getElem]
    exact (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
  rw [actual_profile_remainder_three_sources P g L d hg hL hd hs hdegree Y _ hY,abs_neg]
  unfold mergerCoordinatePathResidual handleCoordinatePathResidual separatingCoordinatePathResidual
  rw [← sum_add_distrib,← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  let f (i t : ℕ) :=
    mergerOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L (1/h)+
    handleOperatorResidual P g t ((beforeCoordinate d i t).eraseIdx i) Y L (1/h)+
    separatingFiniteOperatorResidual P g ((beforeCoordinate d i t)[i]!)
      ((beforeCoordinate d i t).eraseIdx i) Y L (1/h)
  change |∑ i ∈ range d.length, ∑ t ∈ range d[i]!, f i t| ≤ _
  calc
    _ ≤ ∑ i ∈ range d.length, |∑ t ∈ range d[i]!, f i t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range d.length, ∑ t ∈ range d[i]!, |f i t| :=
      sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range d.length, ∑ _t ∈ range d[i]!, R := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro t ht
      let w := beforeCoordinate d i t
      let v := w.eraseIdx i
      have hi' := mem_range.mp hi
      have ht' := mem_range.mp ht
      have hiV : i < w.length := by simpa only [w,beforeCoordinate_length] using hi'
      have hself : w[i]! = t := beforeCoordinate_self d i t hi'
      have hperm : (t::v).Perm w := by
        have he : t = w[i] := by
          rw [← hself]
          simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hiV,Option.getD_some]
        simpa only [he] using List.getElem_cons_eraseIdx_perm hiV
      have hlen : (t::v).length = d.length := hperm.length_eq.trans (beforeCoordinate_length _ _ _)
      have hsum : (t::v).sum ≤ d.sum :=
        hperm.sum_eq.trans_le (beforeCoordinate_sum_le d i t hi' ht'.le)
      simp only [f,show beforeCoordinate d i t = w by rfl,hself]
      have hpoint := hEdge t v hlen hsum
      have hcast : ((t::v).sum:ℝ) ≤ (d.sum:ℝ) := by exact_mod_cast hsum
      have hX : ((t::v).sum:ℝ)+M*L ≤ X := add_le_add hcast le_rfl
      have hmono := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hX (2*L-1)) (show 0 ≤ A*K^L by unfold K; positivity)
      exact ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)).trans
          (hpoint.trans (div_le_div_of_nonneg_right hmono (by positivity)))
    _ = (d.sum:ℝ)*R := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      rw [← sum_mul,hcount]
    _ ≤ X*R := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hM0 (Nat.cast_nonneg _))) hR
    _ = _ := by
      have hpow : X^(2*L-1)*X=X^(2*L) := by
        rw [← pow_succ,show 2*L-1+1=2*L by omega]
      change X*(A*K^L*X^(2*L-1)/h^L)=A*(K*X^2)^L/h^L
      rw [mul_pow,← pow_mul,← hpow]
      ring

end WP.HigherOrder.V5
