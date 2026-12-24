import Papers.WP.Proof.Spectral.Huang.Raw.CarrierEuler
import Papers.WP.Proof.Spectral.Huang.Raw.IndexedProductVolume

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

lemma gamma_nat_factorial (c : ℕ) (hc : 1 ≤ c) :
    Real.Gamma (c:ℝ) = ((c-1).factorial:ℝ) := by
  have he : c = (c-1)+1 := by omega
  conv_lhs => rw [he]
  rw [Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial]

/-- The literal labelled carrier weight, with the same WP volume factors,
bounded by the source factorial product and its actual cusp multinomial. -/
theorem carrier_labeled_weight_bound (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k : ℕ, 3 ≤ 2*h₀+a₀+k →
      ∀ p : CarrierPattern k, ∀ q : ComplementaryAllocation p g n h₀ a₀,
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      q.labeledWeight G ≤
        Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)*
          ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial))*
          (∏ C : p.Block,(q.factorialIndex C).factorial:ℝ)/
            ((ambientFactorialIndex g n).factorial:ℝ) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := actual_product_gamma_ratio_indexed P G
  refine ⟨B,κ,hB,hκ,g₀,hg₀,?_⟩
  intro g hg n h₀ a₀ k hst p q Θ hΘ hΘinv
  let a : Option p.Block → ℕ := fun o => o.elim h₀ q.genus
  let b : Option p.Block → ℕ := fun o => o.elim (a₀+k) (fun C => q.cusps C+C.val.card)
  have hs (i : Option p.Block) : Stable (a i) (b i) := by
    cases i with
    | none => change 2 < 2*h₀+(a₀+k); omega
    | some C =>
      have hc := q.property.2.2 C
      change 3 ≤ 2*q.genus C+q.cusps C+C.val.card at hc
      change 2 < 2*q.genus C+(q.cusps C+C.val.card)
      omega
  have hm : complexity h₀ (a₀+k) = carrierComplexity h₀ a₀ k := by
    unfold complexity carrierComplexity
    omega
  have hsum : (∑i : Option p.Block,complexity (a i) (b i)) = complexity g n := by
    simpa only [Fintype.sum_option,a,b,Option.elim_none,Option.elim_some,hm] using
      carrier_complexity_budget q hst
  have hh := h g hg n (Option p.Block) a b hs hsum Θ hΘ hΘinv
  simp only [Fintype.prod_option,Fintype.card_option,Fintype.card_coe,a,b,
    Option.elim_none,Option.elim_some,Nat.add_assoc] at hh
  rw [hm,gamma_nat_factorial _ (by unfold carrierComplexity; omega)] at hh
  have hc (C : p.Block) : Real.Gamma (complexity (q.genus C) (q.cusps C+C.val.card):ℝ) =
      ((q.factorialIndex C).factorial:ℝ) := by
    rw [gamma_nat_factorial _ (complementary_complexity_pos q C)]
    congr 2
    have hp := q.property.2.2 C
    change 3 ≤ 2*q.genus C+q.cusps C+C.val.card at hp
    unfold complexity ComplementaryAllocation.factorialIndex
    omega
  simp_rw [hc] at hh
  have ha : Real.Gamma (complexity g n:ℝ) = ((ambientFactorialIndex g n).factorial:ℝ) := by
    rw [gamma_nat_factorial _ (by unfold complexity; omega)]
    congr 2
  rw [ha] at hh
  let L : ℝ := (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hout := mul_le_mul_of_nonneg_left hh hL
  dsimp only [L] at hout
  unfold ComplementaryAllocation.labeledWeight
  convert hout using 1 <;> ring

end WP.V5.Spectral.RawFollowup
