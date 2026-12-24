import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingPointwise
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRecordCount
import Papers.WP.Proof.Spectral.Huang.Scalar.RawNearSeries

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

lemma separating_choose_sum_bound (g n : ℕ) :
    (∑q:SeparatingAllocation g n,(Nat.choose n q.val.2:ℝ)) ≤ (g+1:ℝ)*2^n := by
  classical
  let p : Fin (g+1) × Fin (n+1) → Prop := fun q =>
    3 ≤ 2*(q.1:ℕ)+(q.2:ℕ)+1 ∧ 3 ≤ 2*(g-q.1)+(n-q.2)+1
  let f : Fin (g+1) × Fin (n+1) → ℝ := fun q => Nat.choose n q.2
  have hc : 0 ≤ ∑q:{z : Fin (g+1) × Fin (n+1) // ¬p z},f q.val :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs := Fintype.sum_subtype_add_sum_subtype p f
  have hsub : (∑q:SeparatingAllocation g n,(Nat.choose n q.val.2:ℝ)) ≤
      ∑q:Fin (g+1) × Fin (n+1),(Nat.choose n q.2:ℝ) := by
    exact (le_add_of_nonneg_right hc).trans_eq hs
  have hi : (∑a:Fin (n+1),(Nat.choose n a:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast (show (∑a:Fin (n+1),Nat.choose n a)=2^n by
      rw [Fin.sum_univ_eq_sum_range]
      exact Nat.sum_range_choose n)
  refine hsub.trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

/-- Both actual ordered separating sectors on the full large-genus raw domain. -/
theorem separating_raw_large_genus (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ B : ℝ, 1 ≤ B ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n r J : ℕ, 1 ≤ r → RawTailDomain g n 1 (r-1) J →
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingNearTail G g n r J ≤
        12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) ∧
      separatingDeepTail G g n r J ≤
        B*Θ*(g+1:ℝ)*2^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  classical
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := separating_weight_binomial P G
  refine ⟨κ,hκ,B,hB,max 3 g₀,by omega,?_⟩
  intro g hg n r J hr hd Θ hΘ hΘinv
  have hg3 : 3 ≤ g := by omega
  have hBT : 0 ≤ B*Θ := by positivity
  have hCJ : 0 < (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
    exact_mod_cast Nat.choose_pos (show J ≤ ambientFactorialIndex g n by
      have hj := hd.2.2.2.2.2.2.1; omega)
  constructor
  · let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)
    have hfixed (d : ℕ) (hdi : d ∈ Icc r J) :
        (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q => separatingDeficit q=d),separatingWeight G q 0) ≤ 6*B*Θ*x d := by
      have hd1 : 1 ≤ d := hr.trans (mem_Icc.mp hdi).1
      have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hsub : (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q => separatingDeficit q=d),separatingWeight G q 0) =
          ∑q:SeparatingDeficitAllocation g n d,separatingWeight G q.val 0 :=
        Finset.sum_subtype (p:=fun q : SeparatingAllocation g n => separatingDeficit q=d)
          (univ.filter (fun q : SeparatingAllocation g n => separatingDeficit q=d))
          (fun q => by simp) (fun q : SeparatingAllocation g n => separatingWeight G q 0)
      rw [hsub]
      have hp (q : SeparatingDeficitAllocation g n d) : separatingWeight G q.val 0 ≤
          B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) := by
        have hh := h g (by omega) n q.val Θ hΘ hΘinv
        have hl := separating_choose_near q.val
        rw [q.property] at hh hl
        exact hh.trans (by gcongr)
      have hcount : (Fintype.card (SeparatingDeficitAllocation g n d):ℝ) ≤ 2*(d+2:ℝ) := by
        exact_mod_cast separating_deficit_allocation_count g n d
      have hratio : 2*(d+2:ℝ)/(d:ℝ) ≤ 6 := (div_le_iff₀ hdp).mpr (by
        have hh : (1:ℝ) ≤ d := by exact_mod_cast hd1
        linarith)
      calc
        _ ≤ ∑_q:SeparatingDeficitAllocation g n d,
            B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) :=
          sum_le_sum (fun q _ => hp q)
        _ = (Fintype.card (SeparatingDeficitAllocation g n d):ℝ)*
            (B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by simp
        _ ≤ (2*(d+2:ℝ))*(B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/
            (Nat.choose (ambientFactorialIndex g n) d:ℝ)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = (2*(d+2:ℝ)/(d:ℝ))*(B*Θ*x d) := by dsimp [x]; ring
        _ ≤ 6*(B*Θ*x d) := mul_le_mul_of_nonneg_right hratio (by dsimp [x]; positivity)
        _ = _ := by ring
    have hrew : separatingNearTail G g n r J =
        ∑d∈Icc r J,∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q => separatingDeficit q=d),separatingWeight G q 0 := by
      rw [sum_fiberwise_eq_sum_filter]
      unfold separatingNearTail
      rw [sum_filter]
      simp only [mem_Icc]
    have hs : (∑d∈Icc r J,x d) ≤ 2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
      have hh := raw_near_scalar_series g n 1 (r-1) J 0 hg3 (by omega) (by omega) hd
      simpa only [show max 1 (r-1+1)=r by omega,mul_zero,pow_zero,mul_one,x] using hh
    rw [hrew]
    calc
      _ ≤ ∑d∈Icc r J,6*B*Θ*x d := sum_le_sum hfixed
      _ = (6*B*Θ)*(∑d∈Icc r J,x d) := (mul_sum ..).symm
      _ ≤ (6*B*Θ)*(2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  · let A : ℝ := B*Θ/(Nat.choose (ambientFactorialIndex g n) J:ℝ)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hp (q : SeparatingAllocation g n) (hq : J < separatingDeficit q) :
        separatingWeight G q 0 ≤ A*(Nat.choose n q.val.2:ℝ) := by
      have hh := h g (by omega) n q Θ hΘ hΘinv
      have hd1 : (1:ℝ) ≤ separatingDeficit q := by exact_mod_cast separating_deficit_pos q
      have hdp : 0 < (separatingDeficit q:ℝ) := by linarith
      have hc := separating_deep_choose q hq
      have hcr : (Nat.choose (ambientFactorialIndex g n) J:ℝ) ≤
          (Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by exact_mod_cast hc
      have hdiv : B*Θ*(Nat.choose n q.val.2:ℝ)/(separatingDeficit q:ℝ) ≤
          B*Θ*(Nat.choose n q.val.2:ℝ) := (div_le_iff₀ hdp).mpr
        (le_mul_of_one_le_right (by positivity) hd1)
      calc
        _ ≤ _ := hh
        _ ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
            (Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) :=
          div_le_div_of_nonneg_right hdiv (Nat.cast_nonneg _)
        _ ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/(Nat.choose (ambientFactorialIndex g n) J:ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hCJ hcr
        _ = _ := by dsimp [A]; ring
    unfold separatingDeepTail
    calc
      _ ≤ ∑q:SeparatingAllocation g n,A*(Nat.choose n q.val.2:ℝ) := by
        apply sum_le_sum
        intro q _
        split_ifs with hq
        · exact hp q hq.2
        · positivity
      _ = A*(∑q:SeparatingAllocation g n,(Nat.choose n q.val.2:ℝ)) := (mul_sum ..).symm
      _ ≤ A*((g+1:ℝ)*2^n) := mul_le_mul_of_nonneg_left (separating_choose_sum_bound g n) hA
      _ = _ := by dsimp [A]; ring

end WP.V5.Spectral.RawFollowup
