import Papers.WP.Proof.Marked.CuspPolynomialSums
import Papers.WP.Proof.Marked.CuspSeparatingLabels
import Papers.WP.Proof.HigherOrder.SeparatingCoefficientSummability

/-! The separating row spends each actual topology loss once. Binomial
selection of anonymous cusps spends at most that loss in cusp degree. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

set_option maxHeartbeats 1100000 in
theorem separatingSeries_cusp_polynomial (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Set.Icc 0 y₀) (t K : ℕ) (d : List ℕ)
    (hProfile : ∀ w : List ℕ, SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y (w++List.replicate n 0)) K)
    (hCusp : SeriesCuspPolynomialThrough (formalCusp P Y) K)
    (hGenus : SeriesCuspPolynomialThrough (formalGenus P Y) K) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K+1 ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = PowerSeries.coeff (K+1)
        (separatingSeries P Y (formalHierarchyJet P Y) (K+1) t (d++List.replicate n 0)) := by
  let L := K+1
  let V := formalHierarchyJet P Y
  let a (j : ℕ) (I : Finset ℕ) (q n : ℕ) :=
    PowerSeries.coeff L (separatingCuspLossSeries P Y V L t d I j q n)
  have hOne (j : ℕ) (I : Finset ℕ) (hI : I ⊆ range d.length) :
      ∃ p : Polynomial ℝ, p.natDegree ≤ L ∧ ∀ n : ℕ,
        p.eval (n:ℝ)=∑ q ∈ range (L+1),(n.choose q:ℝ)*a j I q n := by
    apply finite_cusp_loss_polynomial L (a j I)
    intro q hq
    let s := I.card+q
    let r := 2*j+s
    by_cases hb : Stable j (s+1) ∧ 2 ≤ r ∧ r ≤ L
    · let p₀ := d.length+q+1
      let D := selectedNat d (range d.length \ I)
      let F (m l : ℕ) : Series := C (weight Y l)*∑ u ∈ range (t+l-1),
        C (smallW P Y j (u::(selectedNat d I++List.replicate q 0)))*
          complexityShift (2*j+s)
            (formalProfile P Y (((t+l-2-u)::D)++List.replicate m 0))
      have hFs (l : ℕ) : SeriesCuspPolynomialThrough (fun m => F m l) K := by
        apply series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
        apply series_cusp_polynomial_sum
        intro u _
        apply series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
        simpa only [zero_mul,add_zero] using
          series_cusp_polynomial_affine_shift
            (fun m => formalProfile P Y (((t+l-2-u)::D)++List.replicate m 0))
            K ((2:ℝ)*j+s) 0 (hProfile ((t+l-2-u)::D))
      have hSum (m i : ℕ) : Summable fun l => PowerSeries.coeff i (F m l) := by
        let w := d++List.replicate (m+q) 0
        let J := range q
        let U := I ∪ J.map (cuspIndexShift d.length)
        have hJ : J ⊆ range (m+q) := range_mono (by omega)
        have hU : U ⊆ range w.length := by
          intro k hk
          rcases mem_union.mp hk with hk|hk
          · have hk' := mem_range.mp (hI hk)
            apply mem_range.mpr
            simp only [w,List.length_append,List.length_replicate]
            omega
          · obtain ⟨l,hl,he⟩ := mem_map.mp hk
            change d.length+l=k at he
            have hl' := mem_range.mp (hJ hl)
            apply mem_range.mpr
            simp only [w,List.length_append,List.length_replicate]
            omega
        have hCard : U.card=s := by
          simpa only [U,J,s,card_range] using cuspLabel_partition_card d.length I J hI
        have hSmall : selectedNat w U = selectedNat d I++List.replicate q 0 := by
          simpa only [w,U,J,card_range] using
            selectedNat_append_zero_cusps d (m+q) I J hI hJ
        have hComp : selectedNat w (range w.length \ U) = D++List.replicate m 0 := by
          change selectedNat (d++List.replicate (m+q) 0)
            (range (d++List.replicate (m+q) 0).length \ (I ∪ J.map (cuspIndexShift d.length))) = _
          rw [List.length_append,List.length_replicate,cuspLabel_complement_partition _ _ _ _ hI,
            selectedNat_append_zero_cusps _ _ _ _ sdiff_subset sdiff_subset,
            card_sdiff_of_subset hJ,card_range]
          simp only [J,D,card_range,Nat.add_sub_cancel]
        have hUStable : Stable j (U.card+1) := by rw [hCard]; exact hb.1
        have hsumm := separating_inner_coefficient_summable P t j i w U hU hUStable Y hY
        simpa only [F,PowerSeries.coeff_C_mul,hSmall,hComp,hCard,List.cons_append,
          Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hsumm
      have hF : SeriesCuspPolynomialThrough (fun m => coefficientSum (F m)) K :=
        series_cusp_polynomial_coefficientSum F K hFs (fun m i _ => hSum m i)
      have hIcard : I.card ≤ d.length := by simpa only [card_range] using card_le_card hI
      have hs : s ≤ p₀ := by unfold s p₀; omega
      have hLK : L-r ≤ K := by have hb' := hb.2.1; unfold L; omega
      have hR := ratioSeries_cusp_polynomial_loss Y V (fun m => coefficientSum (F m))
        p₀ j s L hs hb.2.2
        (fun b _ i hi => by
          have h := series_cusp_polynomial_add_markings (formalCusp P Y) (p₀-s+b) K hCusp
          have he : i ≤ K := hi.trans hLK
          simpa only [V,formalHierarchyJet,Nat.add_comm (p₀-s+b)] using h i he)
        (fun b _ i hi => by
          have h := series_cusp_polynomial_add_markings (formalGenus P Y) (p₀+2*b) K hGenus
          have he : i ≤ K := hi.trans hLK
          simpa only [V,formalHierarchyJet,Nat.add_comm (p₀+2*b)] using h i he)
        (fun i hi => hF i (hi.trans hLK))
      obtain ⟨Q,hQ,hQv⟩ := hR
      let Z : Polynomial ℝ := Polynomial.X-Polynomial.C (q:ℝ)
      have hZ : Z.natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have hW : (Q.comp Z).natDegree ≤ L-q :=
        ((Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hZ).trans_eq
          (Nat.mul_one _))).trans hQ).trans (Nat.sub_le_sub_left (by unfold s; omega) _)
      refine ⟨Q.comp Z,hW,?_⟩
      intro n hn
      have hcast : (n:ℝ)-q=((n-q:ℕ):ℝ) := by rw [Nat.cast_sub hn]
      rw [Polynomial.eval_comp]
      simp only [Z,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hcast,hQv]
      have hpEq : p₀+(n-q)=d.length+n+1 := by unfold p₀; omega
      simp only [a,separatingCuspLossSeries,← show s=I.card+q by rfl,
        ← show r=2*j+s by rfl,ite_eq_left hb,hpEq,F,D,V,formalHierarchyJet,List.cons_append]
    · refine ⟨0,by simp,?_⟩
      intro n _
      simp only [a,separatingCuspLossSeries,← show s=I.card+q by rfl,
        ← show r=2*j+s by rfl,ite_eq_right hb,Polynomial.eval_zero,map_zero]
  obtain ⟨q,hq,hv⟩ := polynomial_cusp_finset_sum (range (L+1)) L
    (fun j n => ∑ I ∈ (range d.length).powerset, ∑ m ∈ range (L+1),(n.choose m:ℝ)*a j I m n)
    (fun j _ => polynomial_cusp_finset_sum (range d.length).powerset L
      (fun I n => ∑ m ∈ range (L+1),(n.choose m:ℝ)*a j I m n)
      (fun I hI => hOne j I (mem_powerset.mp hI)))
  refine ⟨q,hq,?_⟩
  intro n
  rw [hv,separatingSeries_append_zero_cusps P Y V L t d n]
  simp only [map_sum,nsmul_eq_mul,PowerSeries.coeff_natCast_mul,a,L]

end WP.HigherOrder
