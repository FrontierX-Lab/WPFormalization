import Papers.WP.Proof.HigherOrder.V5SeparatingTailForcing
import Papers.WP.Proof.Marked.SharpProfileLargeWeight

/-! In the sharp mixed scale the true separating tail outside the retained
finite topology range is controlled by the linear topology estimate. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set

/-- The original separating central operator has the sharp degree bound.
The exact central term is used directly without an expansion assumption. -/
theorem actual_sharp_central_separating_row (P : PsiTheory) :
    ∃ C B δ : ℝ, 0 < C ∧ 0 < B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ M : ℝ, 2 ≤ M → ∀ g t L : ℕ, ∀ d : List ℕ,
        Stable g (t::d).length → 2 ≤ L →
        sharpProfileOrderWeight M L (t::d)/(complexity g (t::d).length:ℝ) < δ →
        ∀ Y ∈ Icc (0:ℝ) y₀,
          |recursiveSeparatingWeightedCentral P g t L d Y| ≤
            C*B^L*((t::d).length+M*L)^L*((t::d).sum+M*L)^(2*L-1)/
              (complexity g (t::d).length:ℝ)^L := by
  obtain ⟨C,B,δ,hC,hB,hδ,hδ1,hCentral⟩ := separating_central_linear_forcing P 1
  refine ⟨C,B,δ,hC,hB,hδ,hδ1,?_⟩
  intro M hM g t L d hs hL hWin Y hY
  let p := (t::d).length
  let K := (p:ℝ)+M*L
  let X := ((t::d).sum:ℝ)+M*L
  let h : ℝ := complexity g p
  have hh : 0 < h := by
    unfold h p
    exact_mod_cast (show 0 < complexity g (t::d).length by unfold Stable complexity at *; omega)
  have hK : 0 ≤ K := by unfold K; positivity
  have hML : (1:ℝ) ≤ M*(L:ℝ) := one_le_mul_of_one_le_of_one_le (by linarith)
    (by exact_mod_cast (show 1≤L by omega))
  have hX1 : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) (t::d).sum]
  have hKS : K ≤ sharpProfileOrderWeight M L (t::d) := by
    change K ≤ K*X^2
    exact le_mul_of_one_le_right hK (by nlinarith)
  have hWin' : K/h < δ := (div_le_div_of_nonneg_right hKS hh.le).trans_lt hWin
  have hSmall : ((d.length+1:ℕ)+M*L/(1:ℝ))/(complexity g (d.length+1):ℝ) < δ := by
    simpa only [K,h,p,List.length_cons,div_one] using hWin'
  have hb := hCentral M hM (by linarith) 1 ⟨zero_lt_one,le_rfl⟩ g t L d
    (by simpa only [List.length_cons] using hs) hL hSmall Y hY
  have hb' : |recursiveSeparatingWeightedCentral P g t L d Y| ≤ C*B^L*K^L/h^L*((t:ℝ)+1) := by
    simpa only [K,h,p,List.length_cons,div_one] using hb
  have ht : (t:ℝ)+1 ≤ X := by
    unfold X
    simp only [List.sum_cons,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) d.sum,hML]
  have hXp : X ≤ X^(2*L-1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hX1 (show 1 ≤ 2*L-1 by omega)
  refine (hb'.trans (mul_le_mul_of_nonneg_left (ht.trans hXp) (by positivity))).trans_eq ?_
  change C*B^L*K^L/h^L*X^(2*L-1)=C*B^L*K^L*X^(2*L-1)/h^L
  ring

end WP.HigherOrder.V5
