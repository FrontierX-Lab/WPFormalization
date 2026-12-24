import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphArithmeticDefinitions

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphArithmetic
open WP.Task2.CoefficientsWindows

lemma stable_exponent_sum (w : ℕ) (l p : Fin w→ℕ) :
    (∑ i,stableCoefficientExponent (l i) (p i))=
      (5*(∑ i,(l i:ℝ))-5*(w:ℝ))/2+∑ i,(p i:ℝ) := by
  have he (i : Fin w) : stableCoefficientExponent (l i) (p i)=
      (5/2:ℝ)*(l i:ℝ)-5/2+(p i:ℝ) := by unfold stableCoefficientExponent;ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem carrier_coefficient_exponent_identity_proof (g h₀ k σ u v w c : ℕ)
    (_hg : 1≤g) (_hc : c=1 ∨ c=2) (l p : Fin w→ℕ)
    (hgenus : (∑ i,(l i:ℝ))=(g:ℝ)-h₀-k+σ+u+v+w+c-1)
    (hslots : (∑ i,(p i:ℝ))=(k:ℝ)-2*σ-u-2*v)
    (_hstable : ∀ i,1≤2*l i+p i-2) :
    (c:ℝ)-1+stableCoefficientExponent g 1-(∑ i,stableCoefficientExponent (l i) (p i))=
      (5*(h₀:ℝ)+3*((k:ℝ)-u-c)-σ-v)/2 := by
  rw [stable_exponent_sum,hgenus,hslots]
  dsimp only [stableCoefficientExponent]
  push_cast
  ring

theorem simple_coefficient_exponent_identity_proof (g q u v w : ℕ)
    (_hg : 1≤g) (_hq : q=1 ∨ q=2) (l p : Fin w→ℕ)
    (hgenus : (∑ i,(l i:ℝ))=(g:ℝ)-q+u+v+w-1)
    (hslots : (∑ i,(p i:ℝ))=2*(q:ℝ)-u-2*v)
    (_hstable : ∀ i,1≤2*l i+p i-2) :
    (∑ i,stableCoefficientExponent (l i) (p i))-stableCoefficientExponent g 1+1=
      (q:ℝ)-(3*(q:ℝ)-3*u-v)/2 := by
  rw [stable_exponent_sum,hgenus,hslots]
  dsimp only [stableCoefficientExponent]
  push_cast
  ring

theorem stable_exterior_complexity_proof (g h₀ k σ u v w c : ℕ)
    (hc : c=1 ∨ c=2) (l p : Fin w→ℕ)
    (hgenus : (∑ i,(l i:ℝ))=(g:ℝ)-h₀-k+σ+u+v+w+c-1)
    (hslots : (∑ i,(p i:ℝ))=(k:ℝ)-2*σ-u-2*v)
    (_hstable : ∀ i,1≤2*l i+p i-2) :
    (∑ i,(2*(l i:ℝ)-2+p i))=2*(g:ℝ)-2*h₀-k+2*c-2+u ∧
      (h₀+k+1≤g → 1≤w) := by
  have he : (∑ i,(2*(l i:ℝ)-2+p i))=2*(g:ℝ)-2*h₀-k+2*c-2+u := by
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    rw [hgenus,hslots]
    ring
  refine ⟨he,?_⟩
  intro hg
  by_contra hw
  have hw0 : w=0 := by omega
  subst w
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at he
  have hgR : (h₀:ℝ)+(k:ℝ)+1≤(g:ℝ) := by exact_mod_cast hg
  rcases hc with rfl|rfl
  · norm_num at he
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) u]
  · norm_num at he
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) u]

end WP.V5.CoefficientsVolume.GraphArithmetic
