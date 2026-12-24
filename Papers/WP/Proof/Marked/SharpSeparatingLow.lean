import Papers.WP.Proof.Marked.SharpSeparatingCompound
import Papers.WP.Proof.Marked.SharpProfileLargeWeight
import Papers.WP.Proof.HigherOrder.V5SeparatingKernelLabels
import Papers.WP.Proof.HigherOrder.V5SeparatingCardinalityIdentity

/-! Exact finite low-loss separating topologies contribute one power per
lost marking and the sharp child scale to all remaining orders. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set Finset PowerSeries

def separatingProfileErrorBudget (B : ℝ) (e E : ℕ → ℝ) (q : ℕ) : ℝ :=
  B^q+∑ i ∈ range q, B^i*(E (q-i)+∑ k ∈ range (q-i),e k)

lemma separatingProfileErrorBudget_nonneg (B : ℝ) (e E : ℕ → ℝ) (q : ℕ)
    (hB : 0 ≤ B) (he : ∀ k, 0 ≤ e k) (hE : ∀ k, 0 ≤ E k) :
    0 ≤ separatingProfileErrorBudget B e E q := add_nonneg (pow_nonneg hB _)
      (sum_nonneg fun i _ => mul_nonneg (pow_nonneg hB _) (add_nonneg (hE _)
        (sum_nonneg fun k _ => he _)))

set_option maxHeartbeats 1300000 in
-- Actual topology labels, nodes and the infinite kernel are all summed.
theorem actual_sharp_retained_separating_fixed_loss (P : PsiTheory) :
    ∃ M₀ D B : ℝ, 2 ≤ M₀ ∧ 0 < D ∧ 1 ≤ B ∧
      ∀ M ≥ M₀, Real.exp (2/M) < mergerKernelRadius → ∃ C : ℝ, 0 < C ∧
        ∀ g t L : ℕ, L+1 < g → 2 ≤ L → ∀ d : List ℕ, ∀ Y ∈ Icc (0:ℝ) y₀,
          ∀ e E : ℕ → ℝ, (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ E i) →
          (∀ v : List ℕ, 1 ≤ v.length → ∀ i < L,
            |PowerSeries.coeff i (formalProfile P Y v)| ≤ e i*sharpProfileOrderWeight M i v^i) →
          (∀ g' : ℕ, ∀ v : List ℕ, 1 ≤ v.length → Stable g' v.length →
            ∀ i : ℕ, 1 ≤ i → i < L →
              |profile P g' v Y-truncationValue (formalProfile P Y v) i
                  (1/(complexity g' v.length:ℝ))| ≤
                E i*sharpProfileOrderWeight M i v^i/(complexity g' v.length:ℝ)^i) →
          ∀ j s : ℕ, s ≤ d.length → Stable j (s+1) → 2 ≤ 2*j+s → 2*j+s < L →
            let r := 2*j+s
            let h := (complexity g (t::d).length:ℝ)
            let K := ((t::d).length:ℝ)+M*L
            let X := ((t::d).sum:ℝ)+M*L
            |separatingCardinalityRemainder P g t L d Y j s| ≤
              C*D^r*K^L*X^(2*(L-r))/h^L*separatingProfileErrorBudget B e E (L-r) := by
  obtain ⟨M₀,D₀,B,hM₀,hD₀,hB,hComp⟩ := actual_sharp_large_component_profile P
  obtain ⟨T,hT,hSmall⟩ := smallW_real_uniform_complexity_bound P
  obtain ⟨Kw,_A₀,hρ,hKw,_hA₀,hKern,_hAbs⟩ := selected_actual_kernel_geometric_bounds
  let D := 3*T*D₀
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  refine ⟨M₀,D,B,hM₀,by unfold D; positivity,hB,?_⟩
  intro M hM hGap
  let β := 2/M
  obtain ⟨C,hC,hMom⟩ := exponential_geometric_moment (by linarith : 0 < mergerKernelRadius)
    hGap hKw 0
  refine ⟨C,hC,?_⟩
  intro g t L hg hL d Y hY e E he hE hPC hPR j s hs hJS hr₂ hrL
  dsimp only
  let p := d.length+1
  let r := 2*j+s
  let q := L-r
  let h : ℝ := complexity g p
  let K := (p:ℝ)+M*L
  let X := ((t::d).sum:ℝ)+M*L
  let S := K*X^2
  let U := separatingProfileErrorBudget B e E q
  let F := D₀^r*S^q/h^L*U
  let F' := F/Real.exp (β*(t::d).sum)
  have hp : 1 ≤ p := by unfold p; omega
  have hsp : s < p := by unfold p; omega
  have hM2 : 2 ≤ M := hM₀.trans hM
  have hM0 : 0 < M := by linarith
  have hLh : (L:ℝ) ≤ h := by
    unfold h p
    exact_mod_cast (show L≤complexity g (d.length+1) by unfold complexity; omega)
  have hrh : (2:ℝ)*r ≤ h := by
    unfold h p r
    exact_mod_cast (show 2*(2*j+s)≤complexity g (d.length+1) by unfold complexity; omega)
  have hh : 0 < h := (show (0:ℝ) < L by exact_mod_cast (show 0<L by omega)).trans_le hLh
  have hK : (p:ℝ)+r ≤ K := by
    have hr : (r:ℝ) ≤ L := by exact_mod_cast hrL.le
    have hML := mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg (α := ℝ) L)
    unfold K
    nlinarith only [hr,hML,Nat.cast_nonneg (α := ℝ) L]
  have hU : 0 ≤ U := separatingProfileErrorBudget_nonneg B e E q (zero_le_one.trans hB) he hE
  have hF : 0 ≤ F := by unfold F S K X; positivity
  have hF' : 0 ≤ F' := div_nonneg hF (Real.exp_pos _).le
  obtain ⟨hjg,hLarge⟩ := low_loss_split_child_valid_of_genus g p j s L hg hrL.le hsp
  let R (I : Finset ℕ) (l u : ℕ) : ℝ :=
    let v := (t+l-2-u)::selectedNat d ((range d.length) \ I)
    (W P (g-j) (p-s) Y/W P g p Y)*profile P (g-j) v Y-
      truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s*
        complexityShift (r:ℝ) (formalProfile P Y v)) L (1/h)
  have hAtom (I : Finset ℕ) (hI : I ∈ powersetCard s (range d.length)) (l u : ℕ)
      (hu : u < t+l-1) : |R I l u| ≤ F'*Real.exp (β*((t::d).sum+l)) := by
    obtain ⟨hIs,hCard⟩ := mem_powersetCard.mp hI
    let v := (t+l-2-u)::selectedNat d ((range d.length) \ I)
    have hv : v.length=p-s := by
      unfold v
      rw [List.length_cons,selectedNat_cardinality_length d _ sdiff_subset,
        card_sdiff_of_subset hIs,card_range,hCard]
      unfold p
      omega
    have hv1 : 1 ≤ v.length := by omega
    have hvS : v.sum ≤ (t::d).sum+l := by
      have hs' := selectedNat_sum_le d ((range d.length) \ I)
      unfold v
      simp only [List.sum_cons]
      omega
    have hvStable : Stable (g-j) v.length := by rwa [hv]
    have hvh : (complexity (g-j) v.length:ℝ) = h-(r:ℝ) := by
      rw [hv,eq_sub_iff_add_eq]
      unfold h
      exact_mod_cast (show complexity (g-j) (p-s)+r=complexity g p by
        unfold Stable at hLarge
        unfold complexity r
        omega)
    have hpc (i : ℕ) (hi : i < q) :
        |PowerSeries.coeff i (formalProfile P Y v)| ≤ e i*sharpProfileOrderWeight M i v^i :=
      hPC v hv1 i (by unfold q r at hi; omega)
    have hpr (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
        |profile P (g-j) v Y-truncationValue (formalProfile P Y v) i (1/(h-r))| ≤
          E i*sharpProfileOrderWeight M i v^i/(h-r)^i := by
      rw [← hvh]
      exact hPR (g-j) v hv1 hvStable i hi (by unfold q r at hi'; omega)
    have hComp' := hComp M hM g p j s L hjg hsp hLarge (by omega) hrL v hv
      (t::d).sum l hvS Y hY e E he hE hrh hLh hpc hpr
    have hEq : F'*Real.exp (β*((t::d).sum+l)) = F*Real.exp (β*l) := by
      unfold F'
      rw [mul_add,Real.exp_add]
      field_simp
    rw [hEq]
    change |(W P (g-j) (p-s) Y/W P g p Y)*profile P (g-j) v Y-
      truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s*
        complexityShift (r:ℝ) (formalProfile P Y v)) L (1/h)| ≤ _
    convert hComp' using 1
    simp only [F,β,U,S,K,X,separatingProfileErrorBudget]
    rw [show (2:ℝ)*l/M=(2/M)*l by ring]
    dsimp only [r,q,h]
    ring
  have hk := hMom (fun l => (weight Y l:ℂ)) (fun l => by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hKern Y hY l) β le_rfl
  simp only [pow_zero,one_mul,Complex.norm_real,Real.norm_eq_abs] at hk
  have hb := (actual_separating_cardinality_exponential_kernel_bound P T hT hSmall j s t d
    hJS hr₂ K F' β C Y (by simpa only [p,r,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hK)
    hF' hC.le hY hk.1 hk.2 R hAtom).2
  have hEq : (∑' l : ℕ, weight Y l * (∑ I ∈ powersetCard s (range d.length),
      ∑ u ∈ range (t+l-1), smallW P Y j (u::selectedNat d I)*R I l u)) =
        separatingCardinalityRemainder P g t L d Y j s := by
    apply tsum_congr
    intro l
    congr 1
    apply sum_congr rfl
    intro I hI
    rw [separating_atom_remainder_identity]
    have hCard := (mem_powersetCard.mp hI).2
    simp only [hCard]
    rfl
  rw [hEq] at hb
  refine hb.trans_eq ?_
  have hPow : K^r*K^q=K^L := by
    rw [← pow_add,Nat.add_sub_of_le hrL.le]
  change C*(3*T*K)^r*(F/Real.exp (β*(t::d).sum))*Real.exp (β*(t::d).sum) =
    C*(3*T*D₀)^r*K^L*X^(2*q)/h^L*U
  calc
    _ = C*(3*T*K)^r*F := by field_simp
    _ = C*(3*T*D₀)^r*(K^r*K^q)*X^(2*q)/h^L*U := by
      unfold F S
      simp only [mul_pow,← pow_mul]
      ring
    _ = _ := by rw [hPow]

end WP.HigherOrder.V5
