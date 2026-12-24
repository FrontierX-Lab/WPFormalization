import Papers.WP.Proof.Marked.SharpProfileChildWeight
import Papers.WP.Proof.Marked.SharpSeparatingScalarCore
import Papers.WP.Proof.HigherOrder.V5FiniteShiftRemainder

/-! The actual large component in a retained separating configuration uses
the scalar core and the sharp lower-order profile, with the exact loss. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries Finset WP.Analysis

set_option maxHeartbeats 1200000 in
-- The scalar core, translated actual profile and full ratio agree term by term.
theorem actual_sharp_large_component_profile (P : PsiTheory) :
    ∃ M₀ D B : ℝ, 2 ≤ M₀ ∧ 0 < D ∧ 1 ≤ B ∧
      ∀ M ≥ M₀, ∀ g p j s L : ℕ, j ≤ g → s < p → Stable (g-j) (p-s) →
        1 ≤ 2*j+s → 2*j+s < L → ∀ v : List ℕ, v.length=p-s → ∀ d l : ℕ, v.sum≤d+l →
        ∀ Y ∈ Icc (0:ℝ) y₀, ∀ e E : ℕ → ℝ, (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ E i) →
        let r := 2*j+s
        let q := L-r
        let h := (complexity g p:ℝ)
        let S := ((p:ℝ)+M*L)*((d:ℝ)+M*L)^2
        2*(r:ℝ) ≤ h → (L:ℝ) ≤ h →
        (∀ i < q, |PowerSeries.coeff i (formalProfile P Y v)| ≤
          e i*(((v.length:ℝ)+M*i)*((v.sum:ℝ)+M*i)^2)^i) →
        (∀ i : ℕ, 1 ≤ i → i ≤ q →
          |profile P (g-j) v Y-truncationValue (formalProfile P Y v) i (1/(h-r))| ≤
            E i*(((v.length:ℝ)+M*i)*((v.sum:ℝ)+M*i)^2)^i/(h-r)^i) →
        |(W P (g-j) (p-s) Y/W P g p Y)*profile P (g-j) v Y-
          truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s*
            complexityShift (r:ℝ) (formalProfile P Y v)) L (1/h)| ≤
          D^r*S^q/h^L*Real.exp (2*l/M)*
            (B^q+∑ i ∈ range q, B^i*(E (q-i)+∑ k ∈ range (q-i), e k)) := by
  obtain ⟨M₀,C,B,hM₀,hC,hB,hCore⟩ := sharp_separating_scalar_core P
  obtain ⟨_Kw,A₀,_hρ,_hKw,hA₀,_hw,hA⟩ := selected_actual_kernel_geometric_bounds
  let D := A₀*C*Real.exp 3
  refine ⟨M₀,D,B,hM₀,by unfold D; positivity,hB,?_⟩
  intro M hM g p j s L hj hs hstable hr₁ hrL v hv d l hvD Y hY e E he hE
  dsimp only
  intro hrh hLh hPC hPR
  let r := 2*j+s
  let q := L-r
  let Z := (p:ℝ)+M*L
  let X := (d:ℝ)+M*L
  let S := Z*X^2
  let h : ℝ := complexity g p
  let eβ := Real.exp (2*l/M)
  let R := B^q+∑ i ∈ range q,B^i*(E (q-i)+∑ k ∈ range (q-i),e k)
  let f := ratioCoreSeries (formalHierarchyJet P Y) p j s
  let F := formalProfile P Y v
  let x := actualLargeRatioCore P g p j s Y
  let y := profile P (g-j) v Y
  have hM1 : 1 ≤ M := (by linarith : (1:ℝ) ≤ M₀).trans hM
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : 0 < h := hL0.trans_le hLh
  have hChildH : 0 < h-(r:ℝ) := by linarith
  have hq : 1 ≤ q := by unfold q r; omega
  have hqL : q ≤ L := Nat.sub_le _ _
  have hZ : (L:ℝ) ≤ Z := by
    have hh := mul_le_mul_of_nonneg_right hM1 hL0.le
    unfold Z
    nlinarith only [hh,Nat.cast_nonneg (α := ℝ) p]
  have hX : 1 ≤ X := by
    have hh := mul_le_mul_of_nonneg_right hM1 hL0.le
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    unfold X
    nlinarith only [hh,hL',Nat.cast_nonneg (α := ℝ) d]
  have hZS : Z ≤ S := by unfold S; exact le_mul_of_one_le_right (hL0.le.trans hZ) (by nlinarith)
  have hSL : (L:ℝ) ≤ S := hZ.trans hZS
  have hS : 0 ≤ S := hL0.le.trans hSL
  have heβ1 : 1 ≤ eβ := Real.one_le_exp (by positivity)
  have heβ : 0 ≤ eβ := zero_le_one.trans heβ1
  have hvp : (v.length:ℝ) ≤ (p:ℝ)+1 := by
    rw [hv]
    have hh : ((p-s:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.sub_le p s
    linarith
  have hvD' : (v.sum:ℝ) ≤ (d:ℝ)+l := by exact_mod_cast hvD
  have hChild (i : ℕ) (hi : i ≤ q) :
      (((v.length:ℝ)+M*i)*((v.sum:ℝ)+M*i)^2)^i ≤ S^i*eβ := by
    rw [mul_pow,← pow_mul,show S^i=((p:ℝ)+M*L)^i*((d:ℝ)+M*L)^(2*i) by
      unfold S Z X; rw [mul_pow,← pow_mul]]
    exact sharp_profile_child_weight p v.length d v.sum l M i L
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hM1 (by unfold q r at hi; omega) hvp hvD'
  have hPC' (i : ℕ) (hi : i < q) : |PowerSeries.coeff i F| ≤ (e i*eβ)*S^i :=
    (hPC i hi).trans ((mul_le_mul_of_nonneg_left (hChild i hi.le) (he i)).trans_eq (by ring))
  have hPR' (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
      |y-truncationValue F i (1/(h-(r:ℝ)))| ≤ (E i*eβ)*S^i/(h-r)^i :=
    (hPR i hi hiq).trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hChild i hiq) (hE i)).trans_eq (by ring))
      (pow_nonneg hChildH.le _))
  have hShift (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
      |y-truncationValue (complexityShift (r:ℝ) F) i (1/h)| ≤
        (Real.exp (3*(r:ℝ))*eβ*(E i+∑ k ∈ range i,e k))*S^i/h^i := by
    have hh' : (L:ℝ)/h ≤ 1 := (div_le_one hh).mpr hLh
    have hb := actual_shifted_remainder_single_weight y (E i*eβ) F (fun j => e j*eβ) i L
      (hiq.trans hqL) r r S h 1 (Nat.cast_nonneg _) (by rw [abs_of_nonneg (Nat.cast_nonneg _)])
      hSL hh hrh hh' (mul_nonneg (hE _) heβ) (fun i => mul_nonneg (he _) heβ)
      (fun k hk => hPC' k (hk.trans_le hiq)) (hPR' i hi hiq)
    apply hb.trans_eq
    norm_num only
    rw [← sum_mul]
    ring
  have hNorm : |y| ≤ 1 := by
    have hSt' : Stable (g-j) v.length := by rwa [hv]
    obtain ⟨h0,h1⟩ := normalized_profile_bounds P (g-j) v hSt' (by omega) Y hY
    exact (abs_of_nonneg (show 0 ≤ y from h0)).trans_le h1
  obtain ⟨hRC,hRR⟩ := hCore M hM g p j s L hj hs hstable hr₁ hrL Y hY hrh hLh
  have hRC' (i : ℕ) (hi : i < q) : |PowerSeries.coeff i f| ≤ (C^r*B^i)*S^i :=
    (hRC i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hL0.le.trans hZ) hZS _)
      (by positivity))
  have hRR' : |x-truncationValue f q (1/h)| ≤ (C^r*B^q)*S^q/h^q :=
    hRR.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hL0.le.trans hZ) hZS _) (by positivity)) (pow_nonneg hh.le _))
  have hProd := product_remainder_single_weight_uniform x y f (complexityShift (r:ℝ) F) q hq
    S h 1 (C^r*B^q) (fun i => C^r*B^i) (fun i => Real.exp (3*(r:ℝ))*eβ*(E i+∑ k ∈ range i,e k))
    hS hh (by norm_num) (by positivity) (fun i => by positivity)
    (fun i => by
      have hn := sum_nonneg (s := range i) (fun k _ => he k)
      have hm := hE i
      positivity) hNorm hRR' hRC' hShift
  have hBound : |x*y-truncationValue (f*complexityShift (r:ℝ) F) q (1/h)| ≤
      (C*Real.exp 3)^r*S^q/h^q*eβ*R := by
    apply hProd.trans
    have hGeom : (Real.exp 3)^r=Real.exp (3*(r:ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hExp : 1 ≤ Real.exp (3*(r:ℝ))*eβ :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) heβ1
    let T := ∑ i ∈ range q,B^i*(E (q-i)+∑ k ∈ range (q-i),e k)
    have hEq : (∑ i ∈ range q,C^r*B^i*(Real.exp (3*(r:ℝ))*eβ*
        (E (q-i)+∑ k ∈ range (q-i),e k))) = (C^r*Real.exp (3*(r:ℝ))*eβ)*T := by
      unfold T
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [mul_one,hEq]
    have hb : C^r*B^q ≤ Real.exp (3*(r:ℝ))*eβ*(C^r*B^q) :=
      le_mul_of_one_le_left (by positivity) hExp
    have hh' : C^r*B^q + C^r*Real.exp (3*(r:ℝ))*eβ*T ≤
        Real.exp (3*(r:ℝ))*eβ*(C^r*B^q)+C^r*Real.exp (3*(r:ℝ))*eβ*T := add_le_add hb le_rfl
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ S^q/h^q)).trans_eq
    rw [mul_pow C (Real.exp 3) r,hGeom]
    change S^q/h^q*(Real.exp (3*(r:ℝ))*eβ*(C^r*B^q)+C^r*Real.exp (3*(r:ℝ))*eβ*T)=
      C^r*Real.exp (3*(r:ℝ))*S^q/h^q*eβ*(B^q+T)
    ring
  rw [large_component_product_remainder_pairing P g p j s L (formalHierarchyJet P Y)
    (complexityShift (r:ℝ) F) y hrL.le Y hY hj hs hstable]
  have hA' : |A Y|^r/h^r ≤ A₀^r/h^r := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hA Y hY) _) (pow_nonneg hh.le _)
  have hR : 0 ≤ R := add_nonneg (by positivity) (sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (add_nonneg (hE _) (sum_nonneg fun k _ => he _)))
  apply (mul_le_mul hA' hBound (abs_nonneg _) (by positivity)).trans_eq
  have hDen : h^r*h^q=h^L := by rw [← pow_add,Nat.add_sub_of_le hrL.le]
  change A₀^r/h^r*((C*Real.exp 3)^r*S^q/h^q*eβ*R)=D^r*S^q/h^L*eβ*R
  unfold D
  rw [mul_pow, ← hDen]
  ring

end WP.HigherOrder.V5
