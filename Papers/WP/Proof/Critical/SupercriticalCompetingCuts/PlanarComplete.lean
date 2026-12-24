import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarUniform

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP

/-- All small ranks in the original planar branch; the stability and cusp
sums remain inside planarIntegralBound. -/
def allSmallPlanarIntegralBound (P : PsiTheory) (g n : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (g+1),
    if 2 ≤ r ∧ 2*r ≤ g then planarIntegralBound P g n r u else 0

lemma geometric_from_two (q C : ℝ) (hq : 0 ≤ q) (hqHalf : q ≤ 1/2) (hC : 0 ≤ C)
    (N : ℕ) :
    (∑ r ∈ Finset.range (N+2),if 2 ≤ r then C*q^r else 0) ≤ 2*C*q^2 := by
  have hqOne : q < 1 := by linarith
  have hs := hasSum_geometric_of_lt_one hq hqOne
  have hsum : (∑ i ∈ Finset.range N,q^i) ≤ (1-q)⁻¹ :=
    (hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq i)).trans_eq hs.tsum_eq
  have hInv : (1-q)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
    linarith
  have he : (∑ r ∈ Finset.range (N+2),if 2 ≤ r then C*q^r else 0)=
      C*q^2*∑ i ∈ Finset.range N,q^i := by
    rw [show N+2=2+N by omega,Finset.sum_range_add]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceLeDiff,
      ite_false,add_zero,zero_add]
    have hTerm (i : ℕ) : (if 2 ≤ 2+i then C*q^(2+i) else 0)=C*q^2*q^i := by
      rw [ite_eq_left (by omega),pow_add]
      ring
    simp_rw [hTerm]
    exact (Finset.mul_sum ..).symm
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (hsum.trans hInv) (mul_nonneg hC (sq_nonneg q))
  nlinarith only [ht]

/-- The complete original stable planar branch with 2<=r<=g/2 is O_M(u^4),
with ALL ranks and cusp allocations and constants before every g,n,u. -/
theorem all_small_planar_integrals_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ K u₀ : ℝ, 0 < K ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∃ g₀ n₀ : ℕ, 4 ≤ g₀ ∧ 2 ≤ n₀ ∧ ∀ g n : ℕ,
      g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) → ∀ u ∈ Icc (0:ℝ) u₀,
      allSmallPlanarIntegralBound P g n u ≤ K*u^4 := by
  obtain ⟨C,B,w,hC,hB,hw,hw1,g₀,n₀,hg₀,hn₀,hbound⟩ := planar_integral_uniform P M hM
  let u₀ : ℝ := min w (1/(2*(B+1)))
  have hu₀ : 0 < u₀ := lt_min hw (by positivity)
  let K : ℝ := 2*C*B^2
  have hK : 0 < K := by dsimp [K];positivity
  refine ⟨K,u₀,hK,hu₀,(min_le_left _ _).trans hw1,g₀,n₀,hg₀,hn₀,?_⟩
  intro g n hg hn hng u hu
  have huw : u ≤ w := hu.2.trans (min_le_left _ _)
  have hu1 : u ≤ 1 := huw.trans hw1
  have hunonneg : 0 ≤ u := hu.1
  let q : ℝ := B*u^2
  have hq : 0 ≤ q := by dsimp [q];positivity
  have hqHalf : q ≤ 1/2 := by
    have hu' : u ≤ 1/(2*(B+1)) := hu.2.trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp hu'
    have hu2 : u^2 ≤ u := by nlinarith
    have hbu := mul_le_mul_of_nonneg_left hu2 hB.le
    dsimp [q]
    nlinarith
  calc
    _ ≤ ∑ r ∈ Finset.range (g+1),if 2 ≤ r then C*q^r else 0 := by
      apply Finset.sum_le_sum
      intro r _hrange
      by_cases hr : 2 ≤ r
      · rw [ite_eq_left hr]
        by_cases hrg : 2*r ≤ g
        · rw [ite_eq_left ⟨hr,hrg⟩]
          have ht := hbound g n hg hn hng r hr hrg u ⟨hu.1,huw⟩
          have hbase : 1 ≤ (n:ℝ)+(r:ℝ) := by
            have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
            linarith [Nat.cast_nonneg (α:=ℝ) n]
          exact ht.trans (div_le_self (by positivity) (one_le_pow₀ hbase))
        · rw [ite_eq_right (by omega)]
          positivity
      · rw [ite_eq_right hr,ite_eq_right (by omega)]
    _ ≤ 2*C*q^2 := by
      have hg2 : 2 ≤ g := by omega
      have ht := geometric_from_two q C hq hqHalf hC.le (g-1)
      simpa only [show g-1+2=g+1 by omega] using ht
    _ = _ := by dsimp [K,q];ring

end WP.V5.CompetingCuts
