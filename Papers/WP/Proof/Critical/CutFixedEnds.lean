import Papers.WP.Proof.Critical.CutVertexPartition

/-! In (K.11) the specified old ends remain fixed in the marked complement.
Summing the other labels is exactly the same coefficient calculation
with those fixed ends entered in the local boundary degree. -/

noncomputable section
set_option autoImplicit false

namespace WP.Critical

open Finset
open scoped Classical

private def fixedEndSplit {j n : ℕ} (e : Fin j ↪ Fin (j+n)) :
    Fin j ⊕ Fin n ≃ Fin (j+n) := by
  let f : Fin j ≃ {i // i ∈ Set.range e} :=
    Equiv.ofBijective (fun i => ⟨e i,⟨i,rfl⟩⟩)
      ⟨fun i k h => e.injective (congrArg Subtype.val h),fun i => by
        obtain ⟨k,hk⟩ := i.property
        exact ⟨k,Subtype.ext hk⟩⟩
  have hCard : Fintype.card {i : Fin (j+n) // i ∉ Set.range e} = n := by
    rw [Fintype.card_subtype_compl,←Fintype.card_congr f,Fintype.card_fin,Fintype.card_fin]
    omega
  exact (Equiv.sumCongr f (Fintype.equivFinOfCardEq hCard).symm).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range e))

private theorem fixedEndSplit_inl {j n : ℕ} (e : Fin j ↪ Fin (j+n)) (i : Fin j) :
    fixedEndSplit e (Sum.inl i) = e i := rfl

private def assignFreeEnds {j n Q : ℕ} (e : Fin j ↪ Fin (j+n)) (c : Fin Q) :
    (Fin n → Fin Q) ≃ {σ : Fin (j+n) → Fin Q // ∀ i, σ (e i)=c} where
  toFun σ := ⟨fun i => Sum.elim (fun _ => c) σ ((fixedEndSplit e).symm i),fun i => by
    change Sum.elim (fun _ => c) σ ((fixedEndSplit e).symm (e i)) = c
    rw [←fixedEndSplit_inl e i,Equiv.symm_apply_apply]
    rfl⟩
  invFun σ i := σ.val (fixedEndSplit e (.inr i))
  left_inv σ := by
    funext i
    change Sum.elim (fun _ => c) σ ((fixedEndSplit e).symm (fixedEndSplit e (.inr i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv σ := by
    apply Subtype.ext
    funext i
    obtain ⟨i,rfl⟩ := (fixedEndSplit e).surjective i
    change Sum.elim (fun _ => c) (fun i => σ.val (fixedEndSplit e (.inr i)))
      ((fixedEndSplit e).symm (fixedEndSplit e i)) = _
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => exact (σ.property i).symm
    | inr i => rfl

private theorem assignFreeEnds_histogram {j n Q : ℕ} (e : Fin j ↪ Fin (j+n))
    (c d : Fin Q) (σ : Fin n → Fin Q) :
    cutCuspHistogram (assignFreeEnds e c σ).val d =
      (if d=c then j else 0)+cutCuspHistogram σ d := by
  let f := fun i : Fin (j+n) => Finsupp.single ((assignFreeEnds e c σ).val i) (1:ℕ)
  have hSum : (∑ i, f i) = (∑ i : Fin j, Finsupp.single c (1:ℕ)) +
      ∑ i : Fin n, Finsupp.single (σ i) (1:ℕ) := by
    rw [←(fixedEndSplit e).sum_comp f,Fintype.sum_sum_type]
    dsimp only [f,assignFreeEnds,Equiv.coe_fn_mk]
    simp_rw [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  unfold cutCuspHistogram
  change (∑ i, f i) d = _
  rw [hSum,Finsupp.add_apply]
  congr 1
  rw [sum_const,card_univ,Fintype.card_fin,Finsupp.nsmul_apply,Finsupp.single_apply]
  by_cases h : d=c
  · simp [h]
  · simp [h,Ne.symm h]

/-- Exact Gamma coefficient for the conditional assignments with these
particular old labels fixed. Their number is subtracted from the free
allocation, and their ends are counted at the same chosen vertex. -/
theorem cutCuspLabels_gamma_series_fixed_ends {j n Q : ℕ}
    (e : Fin j ↪ Fin (j+n)) (c : Fin Q)
    (a p : Fin Q → ℕ) (hp : ∀ d, 1 ≤ p d) :
    let p' (d : Fin Q) := p d + if d=c then j else 0
    (∑ σ : {σ : Fin (j+n) → Fin Q // ∀ i, σ (e i)=c},
      ∏ d, Real.Gamma (complexity (a d) (p d + cutCuspHistogram σ.val d))) =
        (n.factorial:ℝ)*PowerSeries.coeff n (∏ d, cutLocalCuspSeries (a d) (p' d)) := by
  dsimp only
  have he := ((assignFreeEnds e c).sum_comp (fun σ =>
    ∏ d, Real.Gamma (complexity (a d) (p d + cutCuspHistogram σ.val d)))).symm
  rw [he]
  simp_rw [assignFreeEnds_histogram,←Nat.add_assoc]
  exact cutCuspLabels_gamma_series n Q a (fun d => p d + if d=c then j else 0)
    (fun d => (hp d).trans (Nat.le_add_right _ _))


namespace CutVertexPartition

variable {Q u v w : ℕ} (R : CutVertexPartition Q u v w)

private theorem fixed_ends_localSeries_product
    (j : ℕ) (p : Fin Q → ℕ) (b : Fin w → ℕ) (i₀ : Fin u)
    (h01 : ∀ i, p (R.oneVertex i) = 1) (h02 : ∀ i, p (R.twoVertex i) = 2)
    (hb : ∀ i, Stable (b i) (p (R.stableVertex i))) :
    (∏ c : Fin Q, cutLocalCuspSeries (R.genusVector b c) (p c + if c=R.oneVertex i₀ then j else 0)) =
      cutLocalCuspSeries 0 (1+j)*cutPhi01^(u-1)*cutPhi02^v*
        (∏ i : Fin w, cutStableCuspSeries (complexity (b i) (p (R.stableVertex i)))) := by
  have hOne (i : Fin u) : R.oneVertex i = R.oneVertex i₀ ↔ i = i₀ := by
    unfold oneVertex
    rw [R.vertices.symm.injective.eq_iff,Sum.inl.injEq]
  have hTwo (i : Fin v) : R.twoVertex i ≠ R.oneVertex i₀ := by
    intro h
    have he := congrArg R.vertices h
    simp [twoVertex,oneVertex] at he
  have hStable (i : Fin w) : R.stableVertex i ≠ R.oneVertex i₀ := by
    intro h
    have he := congrArg R.vertices h
    simp [stableVertex,oneVertex] at he
  let f (c : Fin Q) := cutLocalCuspSeries (R.genusVector b c)
    (p c + if c=R.oneVertex i₀ then j else 0)
  have h1 (i : Fin u) : f (R.oneVertex i) =
      if i=i₀ then cutLocalCuspSeries 0 (1+j) else cutPhi01 := by
    dsimp [f]
    rw [h01 i,show R.genusVector b (R.oneVertex i) = 0 by simp [genusVector,oneVertex]]
    simp only [hOne i]
    by_cases hi : i=i₀ <;> simp [hi,cutLocalCuspSeries]
  have h2 (i : Fin v) : f (R.twoVertex i)=cutPhi02 := by
    dsimp [f]
    rw [ite_eq_right (hTwo i),add_zero,h02 i,
      show R.genusVector b (R.twoVertex i)=0 by simp [genusVector,twoVertex]]
    norm_num [cutLocalCuspSeries]
  have h3 (i : Fin w) : f (R.stableVertex i)=
      cutStableCuspSeries (complexity (b i) (p (R.stableVertex i))) := by
    dsimp [f]
    rw [ite_eq_right (hStable i),add_zero,
      show R.genusVector b (R.stableVertex i)=b i by simp [genusVector,stableVertex]]
    exact cutLocalCuspSeries_eq_stable _ _ (hb i)
  have hProd : (∏ i : Fin u, if i=i₀ then cutLocalCuspSeries 0 (1+j) else cutPhi01) =
      cutLocalCuspSeries 0 (1+j)*cutPhi01^(u-1) := by
    rw [←mul_prod_erase univ (fun i : Fin u =>
      if i=i₀ then cutLocalCuspSeries 0 (1+j) else cutPhi01) (mem_univ i₀)]
    simp only [ite_true]
    congr 1
    calc
      _ = ∏ _i ∈ univ.erase i₀, cutPhi01 := by
        apply prod_congr rfl
        intro i hi
        rw [ite_eq_right (mem_erase.mp hi).1]
      _ = _ := by simp
  change (∏ c, f c) = _
  rw [←Equiv.prod_comp R.vertices.symm f,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ i, f (R.oneVertex i))*((∏ i, f (R.twoVertex i))*(∏ i, f (R.stableVertex i))) = _
  simp only [h1,h2,h3,hProd,prod_const,card_univ,Fintype.card_fin]
  ring

private theorem one_fixed_end_gamma_coefficient_majorant
    {n k g : ℕ} (hg : w+2≤g)
    (e : Fin 1 ↪ Fin (1+n)) (p : Fin Q → ℕ) (hp : ∀ d, 1 ≤ p d)
    (hpsum : (∑ c, p c)=2*k)
    (h01 : ∀ i, p (R.oneVertex i)=1) (h02 : ∀ i, p (R.twoVertex i)=2)
    (i₀ : Fin u) (s : Finset (Fin w → ℕ))
    (hs : ∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
      (∑ c, R.genusVector b c)+k+1=g+Q) :
    (∑ b ∈ s, ∑ σ : {σ : Fin (1+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
      ∏ c, Real.Gamma (complexity (R.genusVector b c) (p c+cutCuspHistogram σ.val c))) ≤
      (n.factorial:ℝ)*PowerSeries.coeff n
        (cutCuspAllocationSeries (u-1) (v+1)*cutStableAllocationSeries w (2*g-2+u-w)) := by
  let H := 2*g-2+u-w
  let f := cutCuspAllocationSeries (u-1) (v+1)
  have hStable : ∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
      (∑ i : Fin w, complexity (b i) (p (R.stableVertex i)))=H+w := by
    intro b hb
    exact ⟨(hs b hb).1,R.stableComplexity_budget g k hg p b h01 h02 (hs b hb).1 hpsum (hs b hb).2⟩
  calc
    _ = ∑ b ∈ s,(n.factorial:ℝ)*PowerSeries.coeff n
        (f * ∏ i : Fin w, cutStableCuspSeries (complexity (b i) (p (R.stableVertex i)))) := by
      apply sum_congr rfl
      intro b hb
      rw [cutCuspLabels_gamma_series_fixed_ends e (R.oneVertex i₀) (R.genusVector b) p hp,
        R.fixed_ends_localSeries_product 1 p b i₀ h01 h02 (hs b hb).1]
      have hz : cutLocalCuspSeries 0 (1+1) = cutPhi02 := by norm_num [cutLocalCuspSeries]
      rw [hz]
      dsimp only [f]
      rw [cutCuspAllocationSeries,pow_succ]
      congr 2
      ring
    _ = (n.factorial:ℝ)*(∑ b ∈ s,PowerSeries.coeff n
        (f * ∏ i : Fin w, cutStableCuspSeries (complexity (b i) (p (R.stableVertex i))))) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (cutStableGenus_coefficient_majorant n (fun i => p (R.stableVertex i)) s hStable f
        (cutCuspAllocation_coeff_nonneg _ _)) (Nat.cast_nonneg _)

/-- The complete complement Gamma sum with one particular old boundary
assigned to a planar leaf. The fixed boundary contributes one incidence
to its local degree, giving the same loss as a degree-two vertex. -/
theorem one_fixed_end_gamma_sum_genus_rate
    (k : ℕ) (p : Fin Q → ℕ) (hp : ∀ i, 1≤p i) (hpsum : (∑ c, p c)=2*k)
    (h01 : ∀ i, p (R.oneVertex i)=1) (h02 : ∀ i, p (R.twoVertex i)=2) (i₀ : Fin u)
    (hw : 1≤w) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g≥G, ∀ n : ℕ, ((1+n:ℕ):ℝ) ≤ A*Real.sqrt g →
    ∀ (s : Finset (Fin w → ℕ)) (e : Fin 1 ↪ Fin (1+n)),
      (∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
        (∑ c, R.genusVector b c)+k+1=g+Q) →
      ((∑ b ∈ s, ∑ σ : {σ : Fin (1+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
        ∏ c, Real.Gamma (complexity (R.genusVector b c) (p c+cutCuspHistogram σ.val c))) /
        Real.Gamma ((2*g+(1+n)-2:ℕ):ℝ)) ≤ C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2) := by
  obtain ⟨C,hC,H,hRate⟩ := cutCuspAllocationSum_rate (u-1) (v+1) w hw A hA
  refine ⟨C,hC,max H (w+2),?_⟩
  intro g hg n hn s e hs
  let h := 2*g+(1+n)-2
  have hu : 1≤u := by have := i₀.isLt; omega
  have hh : g≤h := by dsimp only [h]; omega
  have hhR : (g:ℝ)≤h := by exact_mod_cast hh
  have hG : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hgΓ := Real.Gamma_pos_of_pos (hG.trans_le hhR)
  have hn' : (n:ℝ) ≤ A*Real.sqrt h :=
    (le_trans (by exact_mod_cast (by omega : n≤1+n)) hn).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhR) hA.le)
  have hCoeff := R.one_fixed_end_gamma_coefficient_majorant (g:=g)
    (by omega) e p hp hpsum h01 h02 i₀ s hs
  have hb := hRate h n (2*g-2+u-w) (by omega) hn' (by dsimp only [h]; omega)
  have hExp : 1-(w:ℝ)-((v:ℝ)+1)/2 ≤ 0 := by
    have hwR : (1:ℝ)≤w := by exact_mod_cast hw
    linarith [Nat.cast_nonneg (α:=ℝ) v]
  apply (div_le_div_of_nonneg_right hCoeff hgΓ.le).trans
  push_cast at hb
  calc
    _ ≤ C*(h:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2) := by
      simpa only [div_mul_eq_mul_div] using hb
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hG hhR hExp) hC.le


private theorem two_fixed_ends_gamma_coefficient_majorant
    {n k g : ℕ} (hg : w+2≤g)
    (e : Fin 2 ↪ Fin (2+n)) (p : Fin Q → ℕ) (hp : ∀ d, 1 ≤ p d)
    (hpsum : (∑ c, p c)=2*k)
    (h01 : ∀ i, p (R.oneVertex i)=1) (h02 : ∀ i, p (R.twoVertex i)=2)
    (i₀ : Fin u) (s : Finset (Fin w → ℕ))
    (hs : ∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
      (∑ c, R.genusVector b c)+k+1=g+Q) :
    (∑ b ∈ s, ∑ σ : {σ : Fin (2+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
      ∏ c, Real.Gamma (complexity (R.genusVector b c) (p c+cutCuspHistogram σ.val c))) ≤
      (n.factorial:ℝ)*PowerSeries.coeff n
        (cutCuspAllocationSeries (u-1) v*cutStableAllocationSeries (w+1) (2*g-2+u-w)) := by
  let H := 2*g-2+u-w
  let f := cutCuspAllocationSeries (u-1) v
  let d : Fin (w+1) → ℕ := Fin.snoc (fun i => p (R.stableVertex i)) 3
  let addLeaf (b : Fin w → ℕ) : Fin (w+1) → ℕ := Fin.snoc b 0
  let t := s.image addLeaf
  have hInj : Function.Injective addLeaf := by
    intro a b he
    funext i
    simpa [addLeaf] using congrFun he i.castSucc
  have hStable : ∀ b ∈ t, (∀ i, Stable (b i) (d i)) ∧
      (∑ i, complexity (b i) (d i))=H+(w+1) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    constructor
    · refine fun i => Fin.lastCases ?_ (fun j => ?_) i
      · norm_num [addLeaf,d,Stable]
      · simpa [addLeaf,d] using (hs a ha).1 j
    · rw [Fin.sum_univ_castSucc]
      simp only [addLeaf,d,Fin.snoc_castSucc,Fin.snoc_last,complexity]
      have hBudget := R.stableComplexity_budget g k hg p a h01 h02 (hs a ha).1 hpsum (hs a ha).2
      simp only [complexity] at hBudget
      dsimp only [H]
      omega
  calc
    _ = ∑ b ∈ s,(n.factorial:ℝ)*PowerSeries.coeff n
        (f * ∏ i : Fin (w+1), cutStableCuspSeries (complexity (addLeaf b i) (d i))) := by
      apply sum_congr rfl
      intro b hb
      rw [cutCuspLabels_gamma_series_fixed_ends e (R.oneVertex i₀) (R.genusVector b) p hp,
        R.fixed_ends_localSeries_product 2 p b i₀ h01 h02 (hs b hb).1,Fin.prod_univ_castSucc]
      simp only [addLeaf,d,Fin.snoc_castSucc,Fin.snoc_last]
      have hz : cutLocalCuspSeries 0 (1+2) = cutStableCuspSeries (complexity 0 3) := by
        simp [cutLocalCuspSeries]
      rw [hz]
      dsimp only [f,cutCuspAllocationSeries]
      congr 2
      ring
    _ = (n.factorial:ℝ)*(∑ b ∈ t,PowerSeries.coeff n
        (f * ∏ i : Fin (w+1), cutStableCuspSeries (complexity (b i) (d i)))) := by
      rw [mul_sum]
      unfold t
      rw [sum_image hInj.injOn]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (cutStableGenus_coefficient_majorant n d t hStable f
        (cutCuspAllocation_coeff_nonneg _ _)) (Nat.cast_nonneg _)

/-- The complete complement Gamma sum with two distinct prescribed old
boundary labels on one planar leaf. These fixed ends add a stable
complexity-one vertex and give an additional inverse genus factor. -/
theorem two_fixed_ends_gamma_sum_genus_rate
    (k : ℕ) (p : Fin Q → ℕ) (hp : ∀ i, 1≤p i) (hpsum : (∑ c, p c)=2*k)
    (h01 : ∀ i, p (R.oneVertex i)=1) (h02 : ∀ i, p (R.twoVertex i)=2) (i₀ : Fin u)
    (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g≥G, ∀ n : ℕ, ((2+n:ℕ):ℝ) ≤ A*Real.sqrt g →
    ∀ (s : Finset (Fin w → ℕ)) (e : Fin 2 ↪ Fin (2+n)),
      (∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
        (∑ c, R.genusVector b c)+k+1=g+Q) →
      ((∑ b ∈ s, ∑ σ : {σ : Fin (2+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
        ∏ c, Real.Gamma (complexity (R.genusVector b c) (p c+cutCuspHistogram σ.val c))) /
        Real.Gamma ((2*g+(2+n)-2:ℕ):ℝ)) ≤ C*(g:ℝ)^(-(w:ℝ)-(v:ℝ)/2) := by
  obtain ⟨C,hC,H,hRate⟩ := cutCuspAllocationSum_rate (u-1) v (w+1) (by omega) A hA
  refine ⟨C,hC,max H (w+2),?_⟩
  intro g hg n hn s e hs
  let h := 2*g+(2+n)-2
  have hu : 1≤u := by have := i₀.isLt; omega
  have hh : g≤h := by dsimp only [h]; omega
  have hhR : (g:ℝ)≤h := by exact_mod_cast hh
  have hG : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hgΓ := Real.Gamma_pos_of_pos (hG.trans_le hhR)
  have hn' : (n:ℝ) ≤ A*Real.sqrt h :=
    (le_trans (by exact_mod_cast (by omega : n≤2+n)) hn).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhR) hA.le)
  have hCoeff := R.two_fixed_ends_gamma_coefficient_majorant (g:=g)
    (by omega) e p hp hpsum h01 h02 i₀ s hs
  have hb := hRate h n (2*g-2+u-w) (by omega) hn' (by dsimp only [h]; omega)
  have hExp : -(w:ℝ)-(v:ℝ)/2 ≤ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) v]
  apply (div_le_div_of_nonneg_right hCoeff hgΓ.le).trans
  have hExpEq : 1-((w+1:ℕ):ℝ)-(v:ℝ)/2 = -(w:ℝ)-(v:ℝ)/2 := by push_cast; ring
  rw [hExpEq] at hb
  calc
    _ ≤ C*(h:ℝ)^(-(w:ℝ)-(v:ℝ)/2) := by simpa only [div_mul_eq_mul_div] using hb
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hG hhR hExp) hC.le

end CutVertexPartition

end WP.Critical
