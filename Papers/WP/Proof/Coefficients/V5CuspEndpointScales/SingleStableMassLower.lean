import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.ShiftedStableMarkMass

/-! The positive lower point-mass bound for the full actual coefficient
with one stable exterior and all degree-one or degree-two caps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
universe u v

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.GraphCoefficient
open scoped BigOperators Topology

private theorem one_stable_allocation (N : ℕ) (p : Fin 1 → ℕ) (hs : WP.Stable N (p 0)) :
    stableGenusAllocations 1 N p = {fun _ => (⟨N,Nat.lt_succ_self _⟩ : Fin (N+1))} := by
  ext a
  rw [Finset.mem_singleton]
  change (a ∈ Finset.univ.filter (fun a => (∑ i, (a i).val) = N ∧
    ∀ i, WP.Stable (a i).val (p i))) ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.sum_univ_one,Fin.forall_fin_one]
  constructor
  · intro h
    funext i
    fin_cases i
    exact Fin.ext h.1
  · rintro rfl
    exact ⟨rfl,hs⟩

theorem cap_coefficient_at_twice_arity_lower (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b : ℕ) (q : Fin b → ℕ) (hq : ∀ i, 1 ≤ q i) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ∀ i, Fin (q i) → ℝ, (∀ i t, 0 ≤ L i t) →
      D ≤ PowerSeries.coeff (2*b) (capProductSeries P G b q L) := by
  let a (i : Fin b) := realCoeff (iteratedDeriv (q i) (Phi P 0)) 2
  have ha (i) : 0 < a i := marked_coefficient_pos P 0 (q i) 2 (hq i)
    (by unfold WP.Stable; have := hq i; omega)
  refine ⟨∏ i,a i,Finset.prod_pos (fun i _ => ha i),?_⟩
  intro L hL
  have hprod (s : Finset (Fin b)) :
      (∏ i ∈ s, PowerSeries.monomial 2 (a i)) =
        PowerSeries.monomial (2*s.card) (∏ i ∈ s,a i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,ih,Finset.prod_insert hi,PowerSeries.monomial_mul_monomial,
        Finset.card_insert_of_notMem hi]
      rw [show 2+2*s.card = 2*(s.card+1) by omega]
  have hcoef (i : Fin b) (n : ℕ) :=
    boundary_coefficient_sandwich P G 0 (q i) (hq i) (L i) (hL i) n
  have h := coeff_prod_mono Finset.univ (fun i => PowerSeries.monomial 2 (a i))
    (fun i => boundarySeries P G 0 (q i) (L i))
    (fun i _ n => by
      by_cases hn : n=2 <;> simp [PowerSeries.coeff_monomial,hn,(ha i).le])
    (fun i _ n => by simpa only [boundarySeries,PowerSeries.coeff_mk] using (hcoef i n).1)
    (fun i _ n => by
      rw [PowerSeries.coeff_monomial]
      by_cases hn : n=2
      · subst n
        simpa only [ite_true,boundarySeries,PowerSeries.coeff_mk,a] using (hcoef i 2).2.1
      · simpa only [hn,ite_false,boundarySeries,PowerSeries.coeff_mk] using (hcoef i n).1)
    (2*b)
  rwa [hprod,Finset.card_univ,Fintype.card_fin,PowerSeries.coeff_monomial_same] at h

/-- For every fixed inherited cusp shift and genus deficit and any fixed
stable-root degree, the actual complete finite coefficient has a uniform
positive lower mass of the original order. Its value and coefficient use
the same physical boundary data on every arbitrary original sequence. -/
theorem actual_single_stable_classified_mass_ge (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b : ℕ) (q : Fin b → ℕ) (p : Fin 1 → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (d a : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      ∀ᶠ m in atTop,
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        let x := primitiveSaddleX (gs m) (ns m)
        let Q := classifiedGraphSeries P G b 1 (gs m-d) q p Lc Ls
        let V := classifiedGraphValue P G b 1 (gs m-d) q p Lc Ls x
        c*((1-x/xCritical)/Real.sqrt (gs m)) ≤
          PowerSeries.coeff (ns m-a) Q * x^(ns m-a) / V := by
  obtain ⟨D,hD,hCapCoeff⟩ := cap_coefficient_at_twice_arity_lower P G b q hq
  obtain ⟨E,hE,hCapValue⟩ := cap_product_value_uniform_bound P G b q hq hq2 L₀ hL₀
  let y := xCritical/2
  let B := Real.exp ((p 0 : ℝ)*L₀/2)
  let K := ((1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2:ℝ))/2
  have hy : 0 < y := div_pos xCritical_pos_parameter (by norm_num)
  have hB : 0 < B := Real.exp_pos _
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨(D*y^(2*b))*K/(E*B),by positivity,?_⟩
  intro gs ns hg hd
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hNear := (parent_saddle_tendsto gs ns x hg hd hX).mono_right nhdsWithin_le_nhds
  have hlow : ∀ᶠ m in atTop, y ≤ x m := hNear.eventually
    (eventually_ge_nhds (by dsimp only [y]; linarith [xCritical_pos_parameter]))
  have hmass := actual_shifted_stable_mark_mass_endpoint P gs ns hg hd d (p 0) (a+2*b) (hp 0)
  have hlim : K < (1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2:ℝ) := by dsimp only [K] at *; linarith
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  filter_upwards [hX,hlow,hg.eventually_ge_atTop (d+2),hn.eventually_ge_atTop (a+2*b),
    hmass.eventually (eventually_gt_nhds hlim)] with m hx hlow hg hn hmass
  intro Lc Ls hLc hLs
  let N := gs m-d
  let j := ns m-a
  let C := capProductSeries P G b q Lc
  let A := boundarySeries P G N (p 0) (Ls 0)
  let V := classifiedGraphValue P G b 1 N q p Lc Ls (x m)
  let σ := (1-x m/xCritical)/Real.sqrt (gs m)
  have hxI : x m ∈ Ico (0:ℝ) xCritical := ⟨hx.1.1.le,hx.1.2⟩
  have hσ : 0 < σ := div_pos (sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.1.2))
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < gs m by omega)))
  have hStable : WP.Stable N (p 0) := by dsimp only [N]; unfold WP.Stable; omega
  have hAlloc := one_stable_allocation N p hStable
  have hA : stableBoundarySeries P G 1 N p Ls = A := by
    rw [stable_boundary_series_literal,hAlloc,Finset.sum_singleton,Fin.prod_univ_one]
  have hValue : stableGenusValue P 1 N p (x m) = markedF P N (p 0) (x m) := by
    rw [stableGenusValue,hAlloc,Finset.sum_singleton,Fin.prod_univ_one]
  have hRoot := stable_boundary_value_sandwich P G 1 N p hp Ls (fun i t => (hLs i t).1) (x m) hxI
  rw [hValue] at hRoot
  have hF : 0 < markedF P N (p 0) (x m) := markedF_positive_cusp_weight P N (p 0)
    (hp 0) hStable (x m) hxI
  have hVform : V = capProductValue P G b q Lc (x m)*stableBoundaryValue P G 1 N p Ls (x m) :=
    classified_graph_value_factorization P G b 1 N q p hq hq2 hp L₀ hL₀ Lc Ls hLc
      (fun i t => (hLs i t).1) (x m) hxI
  have hc := cap_product_coefficient_nonnegative P G b q hq Lc (fun i t => (hLc i t).1)
  have hCapS := cap_product_hasSum P G b q hq hq2 L₀ hL₀ Lc hLc (x m) ⟨hxI.1,hxI.2.le⟩
  have hCpos := hCapCoeff Lc (fun i t => (hLc i t).1)
  have hCapPos : 0 < capProductValue P G b q Lc (x m) := by
    rw [←hCapS.tsum_eq]
    exact (mul_pos (hD.trans_le hCpos) (pow_pos hx.1.1 (2*b))).trans_le
      (hCapS.summable.le_tsum (2*b) (fun j _ => mul_nonneg (hc j) (pow_nonneg hxI.1 _)))
  have hVpos : 0 < V := by rw [hVform]; exact mul_pos hCapPos (hF.trans_le hRoot.2.1)
  have hBudget : graphBoundaryBudget p Ls ≤ B := by
    simpa only [B,Fin.sum_univ_one] using graph_budget_length_box p Ls L₀ (fun i t => (hLs i t).2)
  have hVbound : V ≤ E*B*markedF P N (p 0) (x m) := by
    rw [hVform,mul_assoc]
    exact mul_le_mul (hCapValue Lc hLc (x m) ⟨hxI.1,hxI.2.le⟩).2
      (hRoot.2.2.trans (mul_le_mul_of_nonneg_right hBudget hF.le)) hRoot.1 hE.le
  have hj : 2*b ≤ j := by dsimp only [j]; omega
  have ha (n : ℕ) := boundary_coefficient_sandwich P G N (p 0) (hp 0)
    (Ls 0) (fun t => (hLs 0 t).1) n
  have hCoeff : PowerSeries.coeff (2*b) C * PowerSeries.coeff (j-2*b) A ≤
      PowerSeries.coeff j (C*A) := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change _ ≤ ∑ n ∈ Finset.range (j+1), PowerSeries.coeff n C * PowerSeries.coeff (j-n) A
    exact Finset.single_le_sum (f := fun n => PowerSeries.coeff n C * PowerSeries.coeff (j-n) A)
      (fun n _ => mul_nonneg (hc n) (by
        simpa only [A,boundarySeries,PowerSeries.coeff_mk] using (ha (j-n)).1))
      (Finset.mem_range.mpr (by omega))
  let F := markedF P N (p 0) (x m)
  let S := realCoeff (iteratedDeriv (p 0) (Phi P N)) (j-2*b)
  have hLocate : S*(x m)^(j-2*b)/F ≥ K*σ := by
    have he : j-2*b = ns m-(a+2*b) := by dsimp only [j]; omega
    change cuspMass P N (p 0) (j-2*b) (x m) ≥ K*σ
    rw [he]
    exact (lt_div_iff₀ hσ).mp hmass |>.le
  have hw : D*y^(2*b) ≤ PowerSeries.coeff (2*b) C*(x m)^(2*b) :=
    mul_le_mul hCpos (pow_le_pow_left₀ hy.le hlow _) (pow_nonneg hy.le _) (hD.trans_le hCpos).le
  have hr : S ≤ PowerSeries.coeff (j-2*b) A := by
    simpa only [S,A,boundarySeries,PowerSeries.coeff_mk] using (ha (j-2*b)).2.1
  have hNum : (D*y^(2*b))*(K*σ*F) ≤ PowerSeries.coeff j (C*A)*(x m)^j := by
    calc
      _ ≤ (PowerSeries.coeff (2*b) C*(x m)^(2*b))*(S*(x m)^(j-2*b)) :=
        mul_le_mul hw ((le_div_iff₀ hF).mp hLocate) (by positivity)
          (by exact mul_nonneg (hD.trans_le hCpos).le (pow_nonneg hxI.1 _))
      _ ≤ (PowerSeries.coeff (2*b) C*(x m)^(2*b))*(PowerSeries.coeff (j-2*b) A*(x m)^(j-2*b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (pow_nonneg hxI.1 _))
          (mul_nonneg (hD.trans_le hCpos).le (pow_nonneg hxI.1 _))
      _ = (PowerSeries.coeff (2*b) C*PowerSeries.coeff (j-2*b) A)*(x m)^j := by
        have hPow : (x m)^(2*b)*(x m)^(j-2*b) = (x m)^j := by
          rw [←pow_add,Nat.add_sub_of_le hj]
        calc
          _ = (PowerSeries.coeff (2*b) C*PowerSeries.coeff (j-2*b) A) *
              ((x m)^(2*b)*(x m)^(j-2*b)) := by ring
          _ = _ := by rw [hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hxI.1 _)
  change ((D*y^(2*b))*K/(E*B))*σ ≤
    PowerSeries.coeff j (classifiedGraphSeries P G b 1 N q p Lc Ls)*(x m)^j/V
  rw [classifiedGraphSeries,hA]
  apply (le_div_iff₀ hVpos).mpr
  calc
    _ ≤ ((D*y^(2*b))*K/(E*B))*σ*(E*B*F) :=
      mul_le_mul_of_nonneg_left hVbound (by positivity)
    _ = (D*y^(2*b))*(K*σ*F) := by field_simp [hE.ne',hB.ne']
    _ ≤ _ := hNum

end WP.V5.Stage1.CuspEndpoint
